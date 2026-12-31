/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Witness.TwoLeafWitness
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.CountConditionsExponential
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.ShareTemperature
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The Lagrange multipliers of the exponential form need not be unique

At the share vector `m⋆` closest to a base law `P⁰` among those whose expected uses meet count
conditions `(a, ā)`, `Skeleton.countConditions_exponential_theory` of
`CountConditionsExponential` supplies Lagrange multipliers `ζ ≥ 0` (one per condition) and
potentials `π` giving the exponential form of the law of `m⋆` and the Pythagorean identity. The
multipliers are in general not determined: listing one condition twice changes neither the set of
vectors meeting the conditions nor, hence, `m⋆`, and a positive multiplier on two copies of one
condition can be split between them in more than one way. That splitting statement is
`Skeleton.countConditions_multiplier_not_unique` of `CountConditionsExponential`; this file
gives a one-rule grammar with two productions as a witness that its hypothesis, a positive
multiplier on the doubled condition, is met.

## Main results

* `CountConditionsMultiplierWitness.doubled_condition_witness` — on the one-rule grammar
  `ReplicatingDivergenceWitness.divGraph` (`s → a | a′`, no references) at the unit charge, with
  the equal-share base on the whole skeleton and the condition "expected uses of `a` at most
  `1/4`" listed twice: the hypotheses of `Skeleton.countConditions_exponential_theory` hold
  for some minimiser `m⋆`, whose rows are `(1/4, 3/4)` (different from the base rows), and every
  multiplier satisfying the row identity puts total `ln 3` on the two copies.

## Modeling decisions

* "Listing condition `j` twice" is, as in `CountConditionsExponential`, the list
  `Matrix.vecCons (a j) a` with bounds `Matrix.vecCons (ā j) ā`: the copy is placed in front, at
  index `0`, the original at `j.succ`.
* The second multiplier of the splitting statement moves all the mass of copy `i₂` onto copy `i₁`
  (or the reverse when `ζ_{i₂} = 0`): every clause reads `ζ` only through sums `Σ_i ζ_i·g_i` with
  `g_{i₁} = g_{i₂}`, the signs of the entries, and the slackness pattern, all of which the move
  preserves.
* The witness is on the whole skeleton (`cut = false`) for both the pricing and the base; the
  rows are functions on the productions `Fin 2`, production `0` being `a`.

## Scope

* The splitting statement of `CountConditionsExponential` needs a condition listed at two distinct
  indices and a positive total multiplier on them; nothing is claimed about the uniqueness of `ζ`
  when every condition is listed once, nor about the potentials `π`.
* The witness is one concrete grammar at the unit charge and the equal-share base; it shows the
  positivity hypothesis of the splitting statement is met, and proves nothing beyond these values.

## Tags

witness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace CountConditionsMultiplierWitness

open Skeleton ReplicatingDivergenceWitness

/-- **A doubled condition with a positive multiplier.** On the one-rule grammar `s → a | a′` at
the unit charge, with the equal-share base on the whole skeleton and the condition "expected uses
of `a` at most `1/4`" listed twice: the hypotheses of `countConditions_exponential_theory` hold
at a minimiser `m⋆` whose rows are `(1/4, 3/4)`, different from the base rows, and every
multiplier satisfying the row identity puts total `ln 3` on the two copies. -/
theorem doubled_condition_witness :
    divGraph.IsAdmissibleGrammar () divGraph.unitCharge ∧
    divGraph.IsPositiveCharge divGraph.unitCharge ∧ divGraph.IsShareVector divGraph.equalShares ∧
    ∃ mstar : divGraph.ProdFun, divGraph.IsShareVector mstar ∧
      divGraph.MeetsCountConditions
        ![fun _ p => if p = 0 then 1 else 0, fun _ p => if p = 0 then 1 else 0] ![1 / 4, 1 / 4]
        (divGraph.drawnUses false divGraph.unitCharge mstar ()) ∧
      (∀ m : divGraph.ProdFun, divGraph.IsShareVector m →
        divGraph.MeetsCountConditions
          ![fun _ p => if p = 0 then 1 else 0, fun _ p => if p = 0 then 1 else 0] ![1 / 4, 1 / 4]
          (divGraph.drawnUses false divGraph.unitCharge m ()) →
        InformationTheory.discreteRelEntropy
            (divGraph.shareLaw false divGraph.unitCharge mstar ())
            (divGraph.shareLaw false divGraph.unitCharge divGraph.equalShares ()) ≤
          InformationTheory.discreteRelEntropy (divGraph.shareLaw false divGraph.unitCharge m
              ())
            (divGraph.shareLaw false divGraph.unitCharge divGraph.equalShares ())) ∧
      divGraph.drawnChart false divGraph.unitCharge mstar =
        (fun _ p => if p = 0 then 1 / 4 else 3 / 4) ∧
      divGraph.drawnChart false divGraph.unitCharge mstar ≠
        divGraph.drawnChart false divGraph.unitCharge divGraph.equalShares ∧
      ∀ (ζ : Fin 2 → ℝ) (π : Unit → ℝ),
        (∀ R (p : divGraph.Production R),
          Real.log (divGraph.drawnChart false divGraph.unitCharge mstar R p /
              divGraph.drawnChart false divGraph.unitCharge divGraph.equalShares R p) =
            -∑ i, ζ i * (![fun _ p => if p = 0 then 1 else 0,
                fun _ p => if p = 0 then 1 else 0] : Fin 2 → divGraph.ProdFun) i R p +
              ∑ S, (divGraph.mult R p S : ℝ) * π S - π R) →
        ζ 0 + ζ 1 = Real.log 3 := by
  have hadm := divGraph_isAdmissibleGrammar
  have hγ : divGraph.IsPositiveCharge divGraph.unitCharge := fun _ _ => one_pos
  have hmb : divGraph.IsShareVector divGraph.equalShares := isShareVector_equalShares
  set a : Fin 2 → divGraph.ProdFun :=
    ![fun _ p => if p = 0 then 1 else 0, fun _ p => if p = 0 then 1 else 0] with ha
  set abar : Fin 2 → ℝ := ![1 / 4, 1 / 4] with habar
  -- the rows of a share vector are its shares halved
  have hchart : ∀ m : divGraph.ProdFun, divGraph.IsShareVector m → ∀ p : Fin 2,
      divGraph.drawnChart false divGraph.unitCharge m () p = m () p / 2 := by
    intro m hm p
    rw [drawnChart_referenceless hadm false hm (L := ()) (fun _ _ => rfl) (u := 1)
      (fun _ => rfl) p]
    simp [Skeleton.n]
  -- with no references the expected uses are the rows
  have huses : ∀ m : divGraph.ProdFun, divGraph.IsShareVector m → ∀ p : Fin 2,
      divGraph.drawnUses false divGraph.unitCharge m () () p =
        divGraph.drawnChart false divGraph.unitCharge m () p := by
    intro m hm p
    have hbal := (conservesFlow_drawnUses hadm false hm).balance ()
    simp only [countInflow_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero,
      Pi.single_eq_same] at hbal
    rw [drawnUses_eq_ruleMass_mul hadm false hm, hbal, one_mul]
  -- the conditions read the use of `a`
  have hmeets : ∀ m : divGraph.ProdFun, divGraph.IsShareVector m →
      (divGraph.MeetsCountConditions a abar (divGraph.drawnUses false divGraph.unitCharge m ()) ↔
        divGraph.drawnChart false divGraph.unitCharge m () 0 ≤ 1 / 4) := by
    intro m hm
    simp only [MeetsCountConditions, Fin.forall_fin_two, ha, habar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.sum_unique, Fin.sum_univ_two, huses m hm]
    norm_num
  have hbase : ∀ p : Fin 2,
      divGraph.drawnChart false divGraph.unitCharge divGraph.equalShares () p = 1 / 2 := by
    intro p
    rw [hchart _ hmb p]
    norm_num [equalShares, unitCharge]
  -- a share vector meeting the conditions
  set m0 : divGraph.ProdFun := fun _ p => if p = 0 then 1 / 2 else 3 / 2 with hm0def
  have hm0 : divGraph.IsShareVector m0 := by
    refine ⟨fun _ p => ?_, fun _ => ?_⟩
    · simp only [hm0def]
      split_ifs <;> norm_num
    · simp only [hm0def, Fin.sum_univ_two, Skeleton.n]
      norm_num
  have hA : divGraph.MeetsCountConditions a abar
      (divGraph.drawnUses false divGraph.unitCharge m0 ()) := by
    rw [hmeets m0 hm0, hchart m0 hm0]
    norm_num [hm0def]
  obtain ⟨mstar, ⟨hms, hmeet⟩, hmin, -⟩ := countConditions_closest_theory divGraph ()
    divGraph.unitCharge hadm false false divGraph.unitCharge divGraph.equalShares hγ hmb 2 a abar
    ⟨m0, hm0, hA⟩
  obtain ⟨ζ, π, -, hslack, hrow, -⟩ := countConditions_exponential_theory divGraph ()
    divGraph.unitCharge hadm false false divGraph.unitCharge divGraph.equalShares hγ hmb 2 a abar
    mstar hms hmeet hmin
  obtain ⟨hQ, hQpos, -⟩ := drawnChart_safe hadm false hms
  set c := divGraph.drawnChart false divGraph.unitCharge mstar with hc
  have hsum1 : c () 0 + c () 1 = 1 := by
    have := hQ.2 ()
    simpa [Fin.sum_univ_two] using this
  have hle : c () 0 ≤ 1 / 4 := (hmeets mstar hms).1 hmeet
  have hc0 : c () 0 = 1 / 4 := by
    by_contra hne
    have hlt : c () 0 < 1 / 4 := lt_of_le_of_ne hle hne
    have hstrict : ∀ i, ∑ R, ∑ p : divGraph.Production R,
        a i R p * divGraph.drawnUses false divGraph.unitCharge mstar () R p < abar i := by
      intro i
      fin_cases i <;> simp [ha, habar, huses mstar hms, ← hc] <;> linarith
    have hz : ∀ i, ζ i = 0 := fun i => hslack i (hstrict i)
    have r0 := hrow () 0
    have r1 := hrow () 1
    simp only [hz, zero_mul, Finset.sum_const_zero, neg_zero, hbase] at r0 r1
    have hlog : Real.log (c () 0 / (1 / 2)) = Real.log (c () 1 / (1 / 2)) := by
      rw [r0, r1]
    have heq := Real.log_injOn_pos (Set.mem_Ioi.2 (div_pos (hQpos () 0) (by norm_num)))
      (Set.mem_Ioi.2 (div_pos (hQpos () 1) (by norm_num))) hlog
    have : c () 0 = c () 1 := by
      field_simp at heq
      linarith
    linarith
  have hcrow : c = fun _ p => if p = 0 then 1 / 4 else 3 / 4 := by
    funext R p
    fin_cases R
    fin_cases p
    · simp [hc0]
    · simp only [Fin.mk_one, one_ne_zero, if_false]
      linarith
  refine ⟨hadm, hγ, hmb, mstar, hms, hmeet, hmin, hcrow, fun h => ?_, fun ζ' π' hrow' => ?_⟩
  · have := congrFun (congrFun h ()) 0
    change c () 0 = _ at this
    rw [hc0, hbase] at this
    norm_num at this
  · have r0 := hrow' () 0
    have r1 := hrow' () 1
    change Real.log (c () 0 / _) = _ at r0
    change Real.log (c () 1 / _) = _ at r1
    rw [hcrow, hbase] at r0 r1
    norm_num [ha, Fin.sum_univ_two] at r0 r1
    have h3 : Real.log 3 = Real.log (3 / 2) - Real.log (1 / 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [h3]
    linarith

end CountConditionsMultiplierWitness

end PricedGrammars
