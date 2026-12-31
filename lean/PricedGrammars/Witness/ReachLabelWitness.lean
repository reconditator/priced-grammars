/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DrawLawInstances
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ReachLabelLaw

/-!
# The reach-label witness: not a conditional at budget two, a conditional at budget one

On the witness grammar `ReachLabelWitness.graph`, `S → ⟨S⟩⟨S⟩ | ⟨R₀⟩ | a`, `R₀ → a` (`S` is
`true`, `R₀` is `false`), with start `S` and target `R₀`, and at every pricing output `P` of an
admissible charge and a share vector, this module computes the reach-label law
`LabeledCopy.reachLaw` on named derivations. At budget two the derivations `S → ⟨R₀⟩, R₀ → a` and
`S → ⟨S⟩⟨S⟩` with both children `S → ⟨R₀⟩, R₀ → a` carry unequal positive odds against `P`, so
the reach-label law is not a conditional of `P`, in particular not `P` conditioned on "`R₀`
occurs", an event of probability below one; at budget one it is `P` conditioned on more than one
node.

## Main results

* `ReachLabelWitness.reachLaw_two_not_cond` — at budget two: two derivations of positive mass
  under both laws with unequal cross-multiplied masses.
* `ReachLabelWitness.reachLaw_two_odds` — the two odds: `c = 1/(1 − P(S → a))` and `c²`, `c > 1`.
* `ReachLabelWitness.reachLaw_one_eq_cond` — at budget one: the reach-label law is
  `ProbabilityTheory.cond` of `P` on `{τ | 1 < DerivationLaw.nodeCount τ}`.
* `ReachLabelWitness.measure_occurs_lt_one` — `P(R₀ occurs) < 1`.
* `ReachLabelWitness.reachLaw_two_ne_cond_occurrence` — `P(R₀ occurs) < 1` and the reach-label law
  at budget two differs from the conditional law of `P` given "`R₀` occurs".

## Modeling decisions

* The derivations are named (`ReachLabelWitness.derivR`, `ReachLabelWitness.derivRef`,
  `ReachLabelWitness.derivBin`, `ReachLabelWitness.derivTerm`); their masses are read through the
  fiber masses of `LabeledCopy.reachLaw_singleton` and the derivation-law point masses.
* `P` is any pricing output of an admissible charge and a share vector; only properness, strict
  positivity and subcriticality of `P` are used.
* "`R₀` occurs" is `0 < τ.visitCount false`; the conditional law is `ProbabilityTheory.cond`.
  `P(R₀ occurs) < 1` because the one-node derivation `S → a` (`ReachLabelWitness.derivTerm`) does
  not use `R₀` and has positive mass. The reach-label law differs from the conditional law given
  occurrence because `reachLaw_two_not_cond` gives two derivations of positive mass under both laws
  with unequal cross-multiplied masses, while a conditional law of `P` has equal cross-multiplied
  masses on derivations of positive conditional mass.

## Scope

This module is a witness: one hand-built grammar showing that the reach-label law at budget two
need not be a conditional of `P` (in particular not the conditional law given occurrence);
nothing here is a result about every admissible grammar or other budgets, nor about how far apart
the two laws are. The odds are computed for two derivations only.

## Tags

witness, reach label, draw law, conditional law
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace ReachLabelWitness

open Skeleton LabeledCopy ReplicatingDuplication ReplicatingAnnotation

/-- The binary production `S → ⟨S⟩⟨S⟩` of the witness grammar. -/
abbrev pBin : graph.Production true := (0 : Fin 3)

/-- The production `S → ⟨R₀⟩` of the witness grammar. -/
abbrev pRef : graph.Production true := (1 : Fin 3)

/-- The terminal production `S → a` of the witness grammar. -/
abbrev pTerm : graph.Production true := (2 : Fin 3)

/-- The one production `R₀ → a` of the witness grammar. -/
abbrev pR : graph.Production false := (0 : Fin 1)

/-- The derivation `R₀ → a` on the witness. -/
def derivR : graph.Derivation false := .node pR fun _ i => Fin.elim0 i

/-- The derivation `S → ⟨R₀⟩`, `R₀ → a` on the witness. -/
def derivRef : graph.Derivation true :=
  .node pRef fun S => Bool.casesOn (motive := fun S => Fin (graph.mult true pRef S) →
    graph.Derivation S) S (fun _ => derivR) (fun i => Fin.elim0 i)

/-- The derivation `S → ⟨S⟩⟨S⟩` with both children `S → ⟨R₀⟩`, `R₀ → a`, on the witness. -/
def derivBin : graph.Derivation true :=
  .node pBin fun S => Bool.casesOn (motive := fun S => Fin (graph.mult true pBin S) →
    graph.Derivation S) S (fun i => Fin.elim0 i) (fun _ => derivRef)

/-- The derivation `S → a` on the witness. -/
def derivTerm : graph.Derivation true := .node pTerm fun _ i => Fin.elim0 i

/-- `S` reaches `R₀` on the witness. -/
theorem reach_true_false : graph.Reach true false :=
  graph.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl pRef (by decide)

/-- `S → ⟨S⟩⟨S⟩` lies in the kept set of the reach row at `S` on the witness. -/
theorem mem_reachKeptSet_pBin : pBin ∈ reachKeptSet graph false true := by
  classical
  simp only [reachKeptSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨true, ⟨0, by decide⟩⟩, by simp [reachEligible, reach_true_false]⟩

/-- `S → ⟨R₀⟩` lies in the kept set of the reach row at `S` on the witness. -/
theorem mem_reachKeptSet_pRef : pRef ∈ reachKeptSet graph false true := by
  classical
  simp only [reachKeptSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨false, ⟨0, by decide⟩⟩, by simp [reachEligible, CountFlow.UsedReaches.refl]⟩

/-- Under rows `P` on the witness, the mass of the kept set at `S` is `P(S → ⟨S⟩⟨S⟩) + P(S → ⟨R₀⟩)`.
-/
theorem sum_reachKeptSet_true (P : graph.ProdFun) :
    ∑ k ∈ reachKeptSet graph false true, P true k = P true pBin + P true pRef := by
  classical
  have h0 : (reachEligible graph false pBin).Nonempty := by
    simpa [reachKeptSet] using mem_reachKeptSet_pBin
  have h1 : (reachEligible graph false pRef).Nonempty := by
    simpa [reachKeptSet] using mem_reachKeptSet_pRef
  rw [reachKeptSet, Finset.sum_filter]
  change ∑ k : Fin 3, (if (reachEligible graph false (R := true) k).Nonempty then P true k
    else 0) = _
  rw [Fin.sum_univ_three, if_pos h0, if_pos h1, if_neg (fun ⟨o, _⟩ => Fin.elim0 o.2), add_zero]

variable (P : graph.ProdFun)

/-- The probability of `R₀ → a` on the witness. -/
theorem prob_derivR : derivR.prob P = P false pR := by
  rw [derivR, Derivation.prob_node, Finset.prod_eq_one (fun o _ => Fin.elim0 o.2), mul_one]

/-- The children of `S → ⟨R₀⟩, R₀ → a` have probability product `P(R₀ → a)` under rows `P` on the
witness. -/
theorem prod_prob_children_derivRef :
    ∏ o : Σ S, Fin (graph.mult true pRef S),
      (Bool.casesOn (motive := fun S => Fin (graph.mult true pRef S) → graph.Derivation S) o.1
        (fun _ => derivR) (fun i => Fin.elim0 i) o.2).prob P = P false pR := by
  have hchild : ∀ o : Σ S, Fin (graph.mult true pRef S),
      (Bool.casesOn (motive := fun S => Fin (graph.mult true pRef S) → graph.Derivation S) o.1
        (fun _ => derivR) (fun i => Fin.elim0 i) o.2).prob P = P false pR := by
    rintro ⟨_ | _, i⟩
    · exact prob_derivR P
    · exact Fin.elim0 i
  rw [Finset.prod_congr rfl fun o _ => hchild o, Finset.prod_const, Finset.card_univ,
    (show Fintype.card (Σ S, Fin (graph.mult true pRef S)) = 1 by
      rw [Fintype.card_sigma]; rfl), pow_one]

/-- The probability of `S → ⟨R₀⟩, R₀ → a` on the witness. -/
theorem prob_derivRef : derivRef.prob P = P true pRef * P false pR := by
  rw [derivRef, Derivation.prob_node, prod_prob_children_derivRef]

/-- The probability of `S → ⟨S⟩⟨S⟩` with both children `S → ⟨R₀⟩, R₀ → a`, on the witness. -/
theorem prob_derivBin : derivBin.prob P = P true pBin * (derivRef.prob P) ^ 2 := by
  rw [derivBin, Derivation.prob_node]
  congr 1
  have hchild : ∀ o : Σ S, Fin (graph.mult true pBin S),
      (Bool.casesOn (motive := fun S => Fin (graph.mult true pBin S) → graph.Derivation S) o.1
        (fun i => Fin.elim0 i) (fun _ => derivRef) o.2).prob P = derivRef.prob P := by
    rintro ⟨_ | _, i⟩
    · exact Fin.elim0 i
    · rfl
  rw [Finset.prod_congr rfl fun o _ => hchild o, Finset.prod_const, Finset.card_univ,
    (show Fintype.card (Σ S, Fin (graph.mult true pBin S)) = 2 by
      rw [Fintype.card_sigma]; rfl)]

/-- The reach row of the witness applies at `S`: `S` is not the target and its kept set is nonempty.
-/
theorem reachRow_applies_true : true ≠ false ∧ (reachKeptSet graph false true).Nonempty :=
  ⟨by decide, ⟨_, mem_reachKeptSet_pRef⟩⟩

/-- Under rows `P` on the witness, the fiber mass of `R₀ → a` at every label is `P(R₀ → a)`. -/
theorem fiberMass_derivR {K : ℕ} (ℓ : ReachLabel K) :
    fiberMass (reachTable graph P false K) derivR ℓ = P false pR := by
  rw [fiberMass_reachTable_of_not_active graph P false (fun h => h.2.1 rfl), prob_derivR]

/-- On the witness, the fiber mass of `S → ⟨R₀⟩, R₀ → a` at the label `pending 1`. -/
theorem fiberMass_derivRef_of_val_eq_zero {K : ℕ} (i : Fin K) (hi : (i : ℕ) = 0) :
    fiberMass (reachTable graph P false K) derivRef (some i) =
      Laps.keepRow (P true) (reachKeptSet graph false true) pRef * P false pR := by
  rw [derivRef, fiberMass_reachTable_node_of_active_zero graph P false i hi reachRow_applies_true,
    prod_prob_children_derivRef]

/-- On the witness, the fiber mass of `S → ⟨R₀⟩, R₀ → a` at the label `pending 2`. -/
theorem fiberMass_derivRef_two :
    fiberMass (reachTable graph P false 2) derivRef (some ⟨1, by decide⟩) =
      Laps.keepRow (P true) (reachKeptSet graph false true) pRef * P false pR := by
  rw [derivRef, fiberMass_reachTable_node_of_active graph P false ⟨1, by decide⟩
    reachRow_applies_true]
  have hs : ∀ o : Σ S, Fin (graph.mult true pRef S),
      fiberMass (reachTable graph P false 2)
          ((Bool.casesOn (motive := fun S => Fin (graph.mult true pRef S) → graph.Derivation S)
            o.1 (fun _ => derivR) (fun i => Fin.elim0 i)) o.2) (reachNext ⟨1, by decide⟩) *
        ∏ o' ∈ Finset.univ.erase o,
          ((Bool.casesOn (motive := fun S => Fin (graph.mult true pRef S) → graph.Derivation S)
            o'.1 (fun _ => derivR) (fun i => Fin.elim0 i)) o'.2).prob P = P false pR := by
    rintro ⟨_ | _, i⟩
    · have he : (Finset.univ.erase (⟨false, i⟩ : Σ S, Fin (graph.mult true pRef S))) = ∅ :=
        Finset.card_eq_zero.1 (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            (show Fintype.card (Σ S, Fin (graph.mult true pRef S)) = 1 by
              rw [Fintype.card_sigma]; rfl)])
      change fiberMass _ derivR _ * _ = _
      rw [fiberMass_derivR, he, Finset.prod_empty, mul_one]
    · exact Fin.elim0 i
  rw [Finset.sum_congr rfl fun o _ => hs o, keepRow_mul_card_inv_mul]

/-- On the witness, the fiber mass of `S → ⟨S⟩⟨S⟩` (children `S → ⟨R₀⟩, R₀ → a`) at the label
`pending 2`. -/
theorem fiberMass_derivBin_two :
    fiberMass (reachTable graph P false 2) derivBin (some ⟨1, by decide⟩) =
      Laps.keepRow (P true) (reachKeptSet graph false true) pBin *
        (Laps.keepRow (P true) (reachKeptSet graph false true) pRef * P false pR *
          derivRef.prob P) := by
  rw [derivBin, fiberMass_reachTable_node_of_active graph P false ⟨1, by decide⟩
    reachRow_applies_true]
  have hn : reachNext (⟨1, by decide⟩ : Fin 2) = some ⟨0, by decide⟩ := rfl
  have hc : ∀ o' : Σ S, Fin (graph.mult true pBin S),
      ((Bool.casesOn (motive := fun S => Fin (graph.mult true pBin S) → graph.Derivation S)
        o'.1 (fun i => Fin.elim0 i) (fun _ => derivRef)) o'.2).prob P = derivRef.prob P := by
    rintro ⟨_ | _, i⟩
    · exact Fin.elim0 i
    · rfl
  have hs : ∀ o : Σ S, Fin (graph.mult true pBin S),
      fiberMass (reachTable graph P false 2)
          ((Bool.casesOn (motive := fun S => Fin (graph.mult true pBin S) → graph.Derivation S)
            o.1 (fun i => Fin.elim0 i) (fun _ => derivRef)) o.2) (reachNext ⟨1, by decide⟩) *
        ∏ o' ∈ Finset.univ.erase o,
          ((Bool.casesOn (motive := fun S => Fin (graph.mult true pBin S) → graph.Derivation S)
            o'.1 (fun i => Fin.elim0 i) (fun _ => derivRef)) o'.2).prob P =
        Laps.keepRow (P true) (reachKeptSet graph false true) pRef * P false pR *
          derivRef.prob P := by
    rintro ⟨_ | _, i⟩
    · exact Fin.elim0 i
    · change fiberMass _ derivRef _ * _ = _
      rw [hn, fiberMass_derivRef_of_val_eq_zero P _ rfl, Finset.prod_congr rfl fun o' _ => hc o',
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        (show Fintype.card (Σ S, Fin (graph.mult true pBin S)) = 2 by
          rw [Fintype.card_sigma]; rfl), pow_one]
  rw [Finset.sum_congr rfl fun o _ => hs o, keepRow_mul_card_inv_mul]

omit P in
/-- The pricing output of an admissible charge at a share vector reads, on the witness, as a row
`P(S → ⟨S⟩⟨S⟩) + P(S → ⟨R₀⟩) + P(S → a) = 1` of positive entries and `P(R₀ → a) = 1`. -/
theorem chart_rows (γ m : graph.ProdFun) (hadm : graph.IsAdmissibleGrammar true γ)
    (hm : graph.IsShareVector m) :
    graph.chart γ m true pBin + graph.chart γ m true pRef + graph.chart γ m true pTerm = 1 ∧
      graph.chart γ m false pR = 1 := by
  obtain ⟨hP, -, -⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have h1 := hP.2 true
  have h2 := hP.2 false
  exact ⟨(Fin.sum_univ_three (fun k : Fin 3 => graph.chart γ m true k)).symm.trans h1,
    (Fin.sum_univ_one (fun k : Fin 1 => graph.chart γ m false k)).symm.trans h2⟩

omit P in
/-- **At budget two the reach-label law is not a conditional of `P`.** On the witness grammar
`S → ⟨S⟩⟨S⟩ | ⟨R₀⟩ | a`, `R₀ → a` with start `S` and target `R₀`, at every pricing output `P` of
an admissible charge and a share vector, the derivations `S → ⟨R₀⟩, R₀ → a` and
`S → ⟨S⟩⟨S⟩` (both children `S → ⟨R₀⟩, R₀ → a`) have positive mass under both `P` and the
reach-label law at budget two, and unequal odds. -/
theorem reachLaw_two_not_cond (γ m : graph.ProdFun) (hadm : graph.IsAdmissibleGrammar true γ)
    (hm : graph.IsShareVector m) :
    ∃ hP : graph.IsProperLaw (graph.chart γ m),
    ∃ (hr : (rootedCopy graph (fun _ => ReachLabel 2) true).IsMaskProductive
          ((rootedCopy graph (fun _ => ReachLabel 2) true).supportMask
            (reachRootTable graph (graph.chart γ m) true false 2)) none)
      (hQ : (livePart graph (fun _ => ReachLabel 2) true
          (reachRootTable graph (graph.chart γ m) true false 2) hr).IsProperLaw
        (liveRows graph (fun _ => ReachLabel 2) true
          (reachRootTable graph (graph.chart γ m) true false 2) hr)),
    ∃ τ τ' : graph.Derivation true,
      0 < graph.derivationMeasure (graph.chart γ m) hP true {τ} ∧
      0 < graph.derivationMeasure (graph.chart γ m) hP true {τ'} ∧
      0 < reachLaw graph (graph.chart γ m) true false 2 hr hQ {τ} ∧
      0 < reachLaw graph (graph.chart γ m) true false 2 hr hQ {τ'} ∧
      reachLaw graph (graph.chart γ m) true false 2 hr hQ {τ} *
          graph.derivationMeasure (graph.chart γ m) hP true {τ'} ≠
        reachLaw graph (graph.chart γ m) true false 2 hr hQ {τ'} *
          graph.derivationMeasure (graph.chart γ m) hP true {τ} := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hns, hQ, -, -⟩ := reach_drawLaw_theory graph true γ m hadm hm false 2
  obtain ⟨hsum, hR⟩ := chart_rows γ m hadm hm
  refine ⟨hP, hns, hQ, derivRef, derivBin, ?_⟩
  set P := graph.chart γ m with hPdef
  have hℓ : reachStartLabel true false 2 = some ⟨1, by decide⟩ := rfl
  have hb := hpos true pBin
  have hr := hpos true pRef
  have ht := hpos true pTerm
  set a := P true pBin + P true pRef with ha
  have ha0 : 0 < a := by positivity
  have hkeep : ∀ p ∈ reachKeptSet graph false true,
      Laps.keepRow (P true) (reachKeptSet graph false true) p = P true p / a := by
    intro p hp
    rw [Laps.keepRow, if_pos hp, sum_reachKeptSet_true, if_neg ha0.ne']
  have m1 : reachLaw graph P true false 2 hns hQ {derivRef} =
      ENNReal.ofReal (P true pRef / a) := by
    rw [reachLaw_singleton graph hP hsub, hℓ, fiberMass_derivRef_two,
      hkeep _ mem_reachKeptSet_pRef, hR, mul_one]
  have m2 : reachLaw graph P true false 2 hns hQ {derivBin} =
      ENNReal.ofReal (P true pBin / a * (P true pRef / a * P true pRef)) := by
    rw [reachLaw_singleton graph hP hsub, hℓ, fiberMass_derivBin_two,
      hkeep _ mem_reachKeptSet_pRef, hkeep _ mem_reachKeptSet_pBin, hR, mul_one, prob_derivRef,
      hR, mul_one]
  have d1 : graph.derivationMeasure P hP true {derivRef} = ENNReal.ofReal (P true pRef) := by
    rw [RootConditioning.derivationMeasure_singleton graph hP hsub, prob_derivRef, hR, mul_one]
  have d2 : graph.derivationMeasure P hP true {derivBin} =
      ENNReal.ofReal (P true pBin * P true pRef ^ 2) := by
    rw [RootConditioning.derivationMeasure_singleton graph hP hsub, prob_derivBin, prob_derivRef,
      hR, mul_one]
  rw [m1, m2, d1, d2]
  refine ⟨ENNReal.ofReal_pos.2 hr, ENNReal.ofReal_pos.2 (by positivity),
    ENNReal.ofReal_pos.2 (by positivity), ENNReal.ofReal_pos.2 (by positivity), ?_⟩
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  intro h
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
  have ha1 : a ≠ 1 := by
    intro h1
    linarith
  have hne : P true pBin * P true pRef ^ 3 * a⁻¹ ≠ 0 := by positivity
  have key : (P true pBin * P true pRef ^ 3 * a⁻¹) * 1 =
      (P true pBin * P true pRef ^ 3 * a⁻¹) * a⁻¹ := by
    linear_combination h
  exact ha1 (inv_eq_one.1 (mul_left_cancel₀ hne key).symm)

/-- **On the witness, `R₀` fails to occur with positive probability** under every pricing output
of an admissible charge and a share vector. -/
theorem measure_occurs_lt_one (γ m : graph.ProdFun) (hadm : graph.IsAdmissibleGrammar true γ)
    (hm : graph.IsShareVector m) (hP : graph.IsProperLaw (graph.chart γ m)) :
    graph.derivationMeasure (graph.chart γ m) hP true {τ | 0 < τ.visitCount false} < 1 := by
  obtain ⟨-, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub true
  have hsub' : {τ : graph.Derivation true | 0 < τ.visitCount false} ⊆ {derivTerm}ᶜ := by
    intro τ hτ he
    have h0 : derivTerm.visitCount false = 0 := rfl
    rw [Set.mem_singleton_iff.1 he, Set.mem_ofPred_eq, h0] at hτ
    exact lt_irrefl 0 hτ
  refine (measure_mono hsub').trans_lt ?_
  rw [prob_compl_eq_one_sub (MeasurableSet.singleton _)]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (derivationMeasure_singleton_ne_zero graph hP hpos hsub derivTerm)

/-- **On the witness, the reach-label law at budget two is not the conditional law given the
occurrence of `R₀`**, and `R₀` fails to occur with positive probability, at every pricing output
of an admissible charge and a share vector. -/
theorem reachLaw_two_ne_cond_occurrence (γ m : graph.ProdFun)
    (hadm : graph.IsAdmissibleGrammar true γ)
    (hm : graph.IsShareVector m) :
    ∃ hP : graph.IsProperLaw (graph.chart γ m),
    ∃ (hr : (rootedCopy graph (fun _ => ReachLabel 2) true).IsMaskProductive
          ((rootedCopy graph (fun _ => ReachLabel 2) true).supportMask
            (reachRootTable graph (graph.chart γ m) true false 2)) none)
      (hQ : (livePart graph (fun _ => ReachLabel 2) true
          (reachRootTable graph (graph.chart γ m) true false 2) hr).IsProperLaw
        (liveRows graph (fun _ => ReachLabel 2) true
          (reachRootTable graph (graph.chart γ m) true false 2) hr)),
      graph.derivationMeasure (graph.chart γ m) hP true
          {τ | 0 < τ.visitCount false} < 1 ∧
      reachLaw graph (graph.chart γ m)
          true false 2 hr hQ ≠
        ProbabilityTheory.cond
          (graph.derivationMeasure (graph.chart γ m) hP true)
          {τ | 0 < τ.visitCount false} := by
  obtain ⟨hP, hns, hQ, τ, τ', -, -, h3, h4, hne⟩ := reachLaw_two_not_cond γ m hadm hm
  refine ⟨hP, hns, hQ, measure_occurs_lt_one γ m hadm hm hP, fun h => hne ?_⟩
  set A := {τ : graph.Derivation true | 0 < τ.visitCount false}
  have key : ∀ σ, 0 < reachLaw graph (graph.chart γ m) true false 2 hns hQ {σ} →
      reachLaw graph (graph.chart γ m) true false 2 hns hQ {σ} =
        (graph.derivationMeasure (graph.chart γ m) hP true A)⁻¹ *
          graph.derivationMeasure (graph.chart γ m) hP true {σ} := by
    intro σ hσ
    rw [h, ProbabilityTheory.cond_apply (MeasurableSet.of_discrete)] at hσ ⊢
    by_cases hmem : σ ∈ A
    · rw [Set.inter_singleton_of_mem hmem]
    · rw [Set.inter_singleton_eq_empty.2 hmem, measure_empty, mul_zero] at hσ
      exact absurd hσ (lt_irrefl 0)
  rw [key τ h3, key τ' h4]
  ring

omit P in
/-- Every rule of the witness reaches `R₀`. -/
theorem reach_false (S : Bool) : graph.Reach S false := by
  cases S
  · exact CountFlow.UsedReaches.refl
  · exact reach_true_false

omit P in
/-- On the witness the one-node derivations from `S` are exactly `S → a`: a derivation from `S`
has more than one node exactly when its root production lies in the kept set of the reach row. -/
theorem one_lt_nodeCount_node_iff (p : graph.Production true)
    (ch : ∀ S, Fin (graph.mult true p S) → graph.Derivation S) :
    1 < DerivationLaw.nodeCount (Derivation.node p ch) ↔ p ∈ reachKeptSet graph false true := by
  classical
  rw [DerivationLaw.nodeCount_node]
  simp only [reachKeptSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hne
    have hz : ∑ c : Σ S, Fin (graph.mult true p S), DerivationLaw.nodeCount (ch c.1 c.2) = 0 :=
      Finset.sum_eq_zero fun c _ => absurd ⟨c, by simp [reachEligible, reach_false]⟩ hne
    omega
  · rintro ⟨o, -⟩
    have := Finset.single_le_sum (f := fun c : Σ S, Fin (graph.mult true p S) =>
      DerivationLaw.nodeCount (ch c.1 c.2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
    have := BranchingGap.nodeCount_ne_zero (ch o.1 o.2)
    omega

omit P in
/-- **At budget one the reach-label law is a conditional of `P`.** On the witness grammar, at
every pricing output `P` of an admissible charge and a share vector, the reach-label law at budget
one is `P` conditioned on the derivation having more than one node, i.e. on the root production
not being `S → a`. -/
theorem reachLaw_one_eq_cond (γ m : graph.ProdFun) (hadm : graph.IsAdmissibleGrammar true γ)
    (hm : graph.IsShareVector m) :
    ∃ hP : graph.IsProperLaw (graph.chart γ m),
    ∃ (hr : (rootedCopy graph (fun _ => ReachLabel 1) true).IsMaskProductive
          ((rootedCopy graph (fun _ => ReachLabel 1) true).supportMask
            (reachRootTable graph (graph.chart γ m) true false 1)) none)
      (hQ : (livePart graph (fun _ => ReachLabel 1) true
          (reachRootTable graph (graph.chart γ m) true false 1) hr).IsProperLaw
        (liveRows graph (fun _ => ReachLabel 1) true
          (reachRootTable graph (graph.chart γ m) true false 1) hr)),
      reachLaw graph (graph.chart γ m) true false 1 hr hQ =
        ProbabilityTheory.cond (graph.derivationMeasure (graph.chart γ m) hP true)
          {τ | 1 < DerivationLaw.nodeCount τ} := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hns', hQ, -, -⟩ := reach_drawLaw_theory graph true γ m hadm hm false 1
  obtain ⟨hsum, -⟩ := chart_rows γ m hadm hm
  refine ⟨hP, hns', hQ, ?_⟩
  classical
  set P := graph.chart γ m with hPdef
  have hℓ : reachStartLabel true false 1 = some ⟨0, by decide⟩ := rfl
  set a := P true pBin + P true pRef with ha
  have ha0 : 0 < a := by
    have := hpos true pBin
    have := hpos true pRef
    positivity
  have hkeep : ∀ p, Laps.keepRow (P true) (reachKeptSet graph false true) p =
      if p ∈ reachKeptSet graph false true then P true p / a else 0 := by
    intro p
    rw [Laps.keepRow, sum_reachKeptSet_true, if_neg ha0.ne']
  set A : Set (graph.Derivation true) := {τ | 1 < DerivationLaw.nodeCount τ} with hA
  have hAc : Aᶜ = {derivTerm} := by
    ext τ
    cases τ with
    | node p ch =>
      simp only [hA, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        one_lt_nodeCount_node_iff p ch]
      constructor
      · intro hp
        obtain ⟨k, hk⟩ := p
        have hk3 : k < 3 := hk
        interval_cases k
        · exact absurd mem_reachKeptSet_pBin hp
        · exact absurd mem_reachKeptSet_pRef hp
        · rw [derivTerm]
          congr 1
          funext S i
          exact Fin.elim0 i
      · intro h hp
        have h1 := (one_lt_nodeCount_node_iff p ch).2 hp
        rw [h, derivTerm, DerivationLaw.nodeCount_node,
          Finset.sum_eq_zero fun c _ => Fin.elim0 c.2] at h1
        exact lt_irrefl 1 h1
  have hPA : graph.derivationMeasure P hP true A = ENNReal.ofReal a := by
    have := isProbabilityMeasure_derivationMeasure hP hsub true
    have h1 := prob_compl_eq_one_sub (μ := graph.derivationMeasure P hP true)
      (MeasurableSet.of_discrete (s := Aᶜ))
    rw [compl_compl, hAc, RootConditioning.derivationMeasure_singleton graph hP hsub, derivTerm,
      Derivation.prob_node, Finset.prod_eq_one (fun o _ => Fin.elim0 o.2), mul_one] at h1
    rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hpos true pTerm).le]
    congr 1
    linarith
  refine Measure.ext_of_singleton fun τ => ?_
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hPA,
    reachLaw_singleton graph hP hsub, hℓ]
  cases τ with
  | node p ch =>
    rw [fiberMass_reachTable_node_of_active_zero graph P false ⟨0, by decide⟩ rfl
      reachRow_applies_true, hkeep]
    by_cases hp : p ∈ reachKeptSet graph false true
    · have hτ : Derivation.node p ch ∈ A := (one_lt_nodeCount_node_iff p ch).2 hp
      rw [if_pos hp, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτ),
        RootConditioning.derivationMeasure_singleton graph hP hsub, Derivation.prob_node,
        ← ENNReal.ofReal_inv_of_pos ha0, ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le)]
      congr 1
      ring
    · have hτ : Derivation.node p ch ∉ A := fun h => hp ((one_lt_nodeCount_node_iff p ch).1 h)
      rw [if_neg hp, zero_mul, ENNReal.ofReal_zero,
        Set.inter_singleton_eq_empty.2 hτ, measure_empty, mul_zero]

/-- **The two odds of the reach-label law at budget two.** On the witness grammar, with `c = 1/(1 −
P(S → a))`, the reach-label law at budget two gives `S → ⟨R₀⟩, R₀ → a` the mass `c` times that under
`P`, and `S → ⟨S⟩⟨S⟩` with both children `S → ⟨R₀⟩, R₀ → a` the mass `c²` times that under `P`; and
`c > 1`. Here the witness grammar is admissible from `S` at the charge `γ`, `m` is a share vector
and `P` is the pricing output at `γ` and `m`. -/
theorem reachLaw_two_odds (γ m : graph.ProdFun) (hadm : graph.IsAdmissibleGrammar true γ)
    (hm : graph.IsShareVector m) :
    ∃ hP : graph.IsProperLaw (graph.chart γ m),
    ∃ (hr : (rootedCopy graph (fun _ => ReachLabel 2) true).IsMaskProductive
          ((rootedCopy graph (fun _ => ReachLabel 2) true).supportMask
            (reachRootTable graph (graph.chart γ m) true false 2)) none)
      (hQ : (livePart graph (fun _ => ReachLabel 2) true
          (reachRootTable graph (graph.chart γ m) true false 2) hr).IsProperLaw
        (liveRows graph (fun _ => ReachLabel 2) true
          (reachRootTable graph (graph.chart γ m) true false 2) hr)),
      1 < (1 - graph.chart γ m true pTerm)⁻¹ ∧
      reachLaw graph (graph.chart γ m) true false 2 hr hQ {derivRef} =
        ENNReal.ofReal (1 - graph.chart γ m true pTerm)⁻¹ *
          graph.derivationMeasure (graph.chart γ m) hP true {derivRef} ∧
      reachLaw graph (graph.chart γ m) true false 2 hr hQ {derivBin} =
        ENNReal.ofReal ((1 - graph.chart γ m true pTerm)⁻¹ ^ 2) *
          graph.derivationMeasure (graph.chart γ m) hP true {derivBin} := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hns, hQ, -, -⟩ := reach_drawLaw_theory graph true γ m hadm hm false 2
  obtain ⟨hsum, hR⟩ := chart_rows γ m hadm hm
  refine ⟨hP, hns, hQ, ?_⟩
  set P := graph.chart γ m with hPdef
  have hℓ : reachStartLabel true false 2 = some ⟨1, by decide⟩ := rfl
  have hb := hpos true pBin
  have hr := hpos true pRef
  have ht := hpos true pTerm
  have hc : 1 - P true pTerm = P true pBin + P true pRef := by linarith
  rw [hc]
  set a := P true pBin + P true pRef with ha
  have ha0 : 0 < a := by positivity
  have hkeep : ∀ p ∈ reachKeptSet graph false true,
      Laps.keepRow (P true) (reachKeptSet graph false true) p = P true p / a := by
    intro p hp
    rw [Laps.keepRow, if_pos hp, sum_reachKeptSet_true, if_neg ha0.ne']
  refine ⟨(one_lt_inv₀ ha0).2 (by linarith), ?_, ?_⟩
  · rw [reachLaw_singleton graph hP hsub, hℓ, fiberMass_derivRef_two,
      hkeep _ mem_reachKeptSet_pRef, RootConditioning.derivationMeasure_singleton graph hP hsub,
      prob_derivRef, hR, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · rw [reachLaw_singleton graph hP hsub, hℓ, fiberMass_derivBin_two,
      hkeep _ mem_reachKeptSet_pRef, hkeep _ mem_reachKeptSet_pBin,
      RootConditioning.derivationMeasure_singleton graph hP hsub, prob_derivBin, prob_derivRef, hR,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end ReachLabelWitness

end PricedGrammars
