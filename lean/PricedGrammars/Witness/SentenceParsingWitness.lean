/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Witness.YieldAutomatonWitness
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Witness: the posterior over the parses of a sentence

A labelled witness for parsing by the posterior. On the "yield = a" skeleton
`s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` (rules `s = 0`, `T = 1`, `U = 2`) with the bodies
`YieldAutomatonWitness.letterBody`, priced at equal shares and the unit charge
(`P(s → ⟨T⟩) = P(s → ⟨U⟩) = P(T → a) = P(T → b) = 1/2`, `P(U → a) = 1`), the sentence `a` has two
parses, at the odds `1/2 : 1/4`, so the posterior gives them `2/3` and `1/3` and the surprisal of
`a` is `−ln (3/4) = ln (4/3)`.

## Main results

* `YieldAutomatonWitness.letter_posterior_theory` — the two parses of `a` (distinct, exactly the
  string observation), their base masses `1/2` and `1/4`, their posterior masses `2/3` and `1/3`,
  and `−ln P(a) = ln (4/3)`, at the unit charge and equal shares.

## Modeling decisions

* The skeleton, the bodies and the pricing are those of `YieldConstraintWitness.yieldGraph` and
  `YieldAutomatonWitness.letterBody`; `P(a) = 3/4` is
  `YieldAutomatonWitness.letter_sentence_theory`.
* The base masses are `Derivation.prob` of the pricing output; the posterior is Mathlib's
  `ProbabilityTheory.cond` of its derivation measure at the string observation of `a`; the
  surprisal is read in `ℝ`.

## Scope

One concrete grammar at one pricing (the unit charge, equal shares): the numbers illustrate the
posterior odds and the surprisal and prove nothing about other grammars.

## Tags

witness, parsing, posterior, surprisal
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace YieldAutomatonWitness

open Skeleton TokenChecker YieldConstraintWitness

/-- **One posterior over two parses.** On the skeleton `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` with
its bodies, at equal shares and the unit charge, the sentence `a` has exactly two parses, of base
masses `1/2` and `1/4`; the posterior given the parses gives them `2/3` and `1/3`, and the surprisal
`−ln P(a)` is `ln (4/3)`. -/
theorem letter_posterior_theory :
    ∃ τ₁ τ₂ : yieldGraph.Derivation 0, τ₁ ≠ τ₂ ∧
      letterBody.stringObs 0 ['a'] = {τ₁, τ₂} ∧
      τ₁.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) = 1 / 2 ∧
      τ₂.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) = 1 / 4 ∧
      (∃ hP : yieldGraph.IsProperLaw
          (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares),
        ProbabilityTheory.cond (yieldGraph.derivationMeasure
            (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) hP 0)
            (letterBody.stringObs 0 ['a']) {τ₁} = 2 / 3 ∧
        ProbabilityTheory.cond (yieldGraph.derivationMeasure
            (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) hP 0)
            (letterBody.stringObs 0 ['a']) {τ₂} = 1 / 3) ∧
      -Real.log (letterBody.stringProb yieldGraph.unitCharge yieldGraph.equalShares 0
          ['a']).toReal = Real.log (4 / 3) := by
  have hadm := yieldGraph_isAdmissibleGrammar
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem (γ := yieldGraph.unitCharge)
    hadm.productive (fun _ _ => one_pos) (isShareVector_equalShares (G := yieldGraph))
  obtain ⟨-, -, -, -, -, -, h34⟩ := letter_sentence_theory
  have hne : letterRoot pSU ≠ letterRoot pST := by
    intro h
    exact absurd (Derivation.node.inj h).1 (show (1 : Fin 2) ≠ 0 by decide)
  have hobs : letterBody.stringObs 0 ['a'] = {letterRoot pSU, letterRoot pST} := by
    ext τ
    rw [BodyAssignment.mem_stringObs, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      cases τ with
      | node p ch =>
        rw [eq_letterRoot p ch h]
        change Fin 2 at p
        fin_cases p
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rintro (rfl | rfl) <;> exact yield_letterRoot _
  have hleaf : ∀ {R : Fin 3} (hR : R ≠ 0) (q : yieldGraph.Production R)
      (Q : yieldGraph.ProdFun), (letterLeaf hR q).prob Q = Q R q := fun hR q Q =>
    Derivation.prob_node_of_mult_eq_zero Q q (fun S => by simp [yieldGraph, hR]) _
  have hU : (letterRoot pSU).prob
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) = 1 / 2 := by
    rw [letterRoot, Derivation.prob_node,
      Fintype.prod_eq_single refU (fun x hx => absurd (eq_refU x) hx)]
    erw [hleaf, chart_yieldGraph, chart_yieldGraph]
    change (![1 / 2, 1 / 2, 1] 0 : ℝ) * ![1 / 2, 1 / 2, 1] 2 = 1 / 2
    simp
  have hT : (letterRoot pST).prob
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) = 1 / 4 := by
    rw [letterRoot, Derivation.prob_node,
      Fintype.prod_eq_single refT (fun x hx => absurd (eq_refT x) hx)]
    erw [hleaf, chart_yieldGraph, chart_yieldGraph]
    change (![1 / 2, 1 / 2, 1] 0 : ℝ) * ![1 / 2, 1 / 2, 1] 1 = 1 / 4
    norm_num
  have hmass : yieldGraph.derivationMeasure
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) hP 0
      (letterBody.stringObs 0 ['a']) = 3 / 4 := by
    rw [← BodyAssignment.stringProb_eq_derivationMeasure_chart yieldGraph 0 _ _
      hP, h34]
  have hcond : ∀ τ ∈ letterBody.stringObs 0 ['a'],
      ProbabilityTheory.cond (yieldGraph.derivationMeasure
          (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) hP 0)
          (letterBody.stringObs 0 ['a']) {τ} =
        (3 / 4)⁻¹ * ENNReal.ofReal
          (τ.prob (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)) := by
    intro τ hτ
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hmass,
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτ),
      RootConditioning.derivationMeasure_singleton _ hP hsub]
  have h43 : ((3 : ℝ≥0∞) / 4)⁻¹ = ENNReal.ofReal (4 / 3) := by
    rw [ENNReal.inv_div (by simp) (by simp), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hmemU : letterRoot pSU ∈ letterBody.stringObs 0 ['a'] := by rw [hobs]; exact Or.inl rfl
  have hmemT : letterRoot pST ∈ letterBody.stringObs 0 ['a'] := by rw [hobs]; exact Or.inr rfl
  refine ⟨letterRoot pSU, letterRoot pST, hne, hobs, hU, hT, ⟨hP, ?_, ?_⟩, ?_⟩
  · rw [hcond _ hmemU, hU, h43, ← ENNReal.ofReal_mul (by norm_num),
      show (4 / 3 * (1 / 2) : ℝ) = 2 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · rw [hcond _ hmemT, hT, h43, ← ENNReal.ofReal_mul (by norm_num),
      show (4 / 3 * (1 / 4) : ℝ) = 1 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · rw [h34, ENNReal.toReal_div, ← Real.log_inv]
    norm_num

end YieldAutomatonWitness

end PricedGrammars
