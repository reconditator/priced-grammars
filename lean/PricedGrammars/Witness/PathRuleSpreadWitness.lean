/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem

/-!
# The relative spread of the size on a path rule and on a branching rule

Two one-rule witness grammars, priced at the unit charge, so that the solved charge `Γ̄` of the
rule is the expected charge, and the expected size, of a derivation from it. On the path rule `S →
a⟨S⟩ | b` the variance of the size is `Γ̄(Γ̄ − 1)`, so the squared relative spread `σ²/Γ̄² = 1 −
1/Γ̄` stays below one at every share vector, however large `Γ̄` is. On the branching rule `S →
⟨S⟩⟨S⟩ | ε` the variance is `Γ̄(Γ̄² − 1)` and the squared relative spread `Γ̄ − 1/Γ̄` grows without
bound with `Γ̄`. Both rules reach every solved charge `Γ̄ > 1` at a share vector.

## Main definitions

* `PathRuleSpreadWitness.stayRule` — one rule with two productions: `true` carries `k`
  references to the rule, `false` none; zero cost.
* `PathRuleSpreadWitness.pathRule` — `stayRule 1`, the rule `S → a⟨S⟩ | b`.
* `PathRuleSpreadWitness.splitRule` — `stayRule 2`, the rule `S → ⟨S⟩⟨S⟩ | ε`.

## Main results

* `PathRuleSpreadWitness.variance_size_stayRule` — on `stayRule k`, at every priced grammar at
  the unit charge, the size has variance `Γ̄(Γ̄ − 1)((k − 1)Γ̄ + 1)`.
* `PathRuleSpreadWitness.exists_stayRule` — on `stayRule k` with `k ≥ 1`, the unit charge prices
  every share vector, and every `x > 1` is the solved charge at some share vector.
* `PathRuleSpreadWitness.variance_size_pathRule`, `PathRuleSpreadWitness.spread_pathRule` — on
  the path rule: variance `Γ̄(Γ̄ − 1)`, squared relative spread `1 − 1/Γ̄ < 1`.
* `PathRuleSpreadWitness.variance_size_splitRule`, `PathRuleSpreadWitness.spread_splitRule` — on
  the branching rule: variance `Γ̄(Γ̄² − 1)`, squared relative spread `Γ̄ − 1/Γ̄`, above any bound
  at some share vector.

## Modeling decisions

* The size is the statistic `Skeleton.Derivation.pathStat` of the unit charge: it counts the
  productions of a derivation. At the unit charge it is also the accumulated charge, and its mean
  is the solved charge `Γ̄`
  (`Skeleton.PricedGrammar.statMean_charge_eq_solvedCharge_apply`).
* Every value is stated at every priced grammar with the unit charge; the existence of priced
  grammars is proved separately, so no statement is vacuous.

## Scope

* The module states no general lemma: everything in `PathRuleSpreadWitness` is about the
  literal one-rule skeletons named there.
* The pair sits beside the normal bound for a corpus total at a priced grammar,
  `PricedGrammars.Skeleton.PricedGrammar.kolmogorovDist_corpusTotal_le`: with the unit charge as
  the statistic, the variance computed here is the `σ²` of its hypothesis on these rules. What is
  proved is the squared relative spread `σ²/Γ̄²` on the family: `1 − 1/Γ̄`, below one, at every
  priced grammar at the unit charge on the path rule, whose solved charges fill `(1, ∞)` up to
  the wall (`PathRuleSpreadWitness.exists_stayRule`); and `Γ̄ − 1/Γ̄`, above any bound at some
  share vector, on the branching rule. Nothing is stated here about a corpus total or about the
  distance in that bound.

## Tags

witness, variance, relative spread, size, path rule, branching rule
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace PricedGrammars

namespace PathRuleSpreadWitness

open Skeleton

/-- **One rule with a stay production carrying `k` references and an exit production**: the
production `true` references the rule `k` times, `false` references nothing; zero cost. -/
abbrev stayRule (k : ℕ) : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then k else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The path rule** `S → a⟨S⟩ | b`. -/
abbrev pathRule : Skeleton Unit := stayRule 1

/-- **The branching rule** `S → ⟨S⟩⟨S⟩ | ε`. -/
abbrev splitRule : Skeleton Unit := stayRule 2

/-- `stayRule k` is productive: its exit production references nothing. -/
theorem stayRule_productive (k : ℕ) : (stayRule k).Productive :=
  fun _ => IsProductive.step false fun _ h => absurd rfl h

/-- **The solved charge on `stayRule k` at the unit charge**: `Γ̄·(1 − k·P(stay)) = 1`, the
expected size of a derivation solving `Γ̄ = 1 + k·P(stay)·Γ̄`. -/
theorem solvedCharge_mul_stayRule (k : ℕ) (P : (stayRule k).PricedGrammar)
    (hc : P.charge = (stayRule k).unitCharge) :
    P.solvedCharge () * (1 - P.output () true * k) = 1 := by
  obtain ⟨-, ⟨hφ, -⟩, -⟩ :=
    P.statistic_moment_system (stayRule k).unitCharge (stayRule k).unitCharge
  have hmean := P.statMean_charge_eq_solvedCharge_apply ()
  rw [hc] at hmean
  have hfun : P.statMean (stayRule k).unitCharge = fun _ => P.solvedCharge () :=
    funext fun R => hmean
  rw [hfun] at hφ
  have hsum : P.output () true + P.output () false = 1 := by
    have := P.output_isProperLaw.2 ()
    simpa [Fintype.sum_bool] using this
  have hφ1 := congrFun hφ ()
  have ho : (stayRule k).pricingOutput P.charge P.shares P.solvedCharge = P.output := rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.univ_unit, Finset.sum_singleton,
    PricedGrammar.meanMat_eq, meanMat, ho, meanMatrix_apply, Fintype.sum_bool, pricedAvg,
    unitCharge, if_true, Bool.false_eq_true, if_false, Nat.cast_zero] at hφ1
  linear_combination hφ1 + hsum

/-- The solved charge on `stayRule k` at the unit charge is positive. -/
theorem solvedCharge_pos_stayRule (k : ℕ) (P : (stayRule k).PricedGrammar)
    (hc : P.charge = (stayRule k).unitCharge) : 0 < P.solvedCharge () := by
  have h := solvedCharge_mul_stayRule k P hc
  refine lt_of_le_of_ne (P.isFixedPoint.1 ()) fun h0 => ?_
  rw [← h0, zero_mul] at h
  exact zero_ne_one h

/-- **The size variance on `stayRule k`**: at every priced grammar at the unit charge, the size
of a derivation has variance `Γ̄(Γ̄ − 1)((k − 1)Γ̄ + 1)`. -/
theorem variance_size_stayRule (k : ℕ) (P : (stayRule k).PricedGrammar)
    (hc : P.charge = (stayRule k).unitCharge) :
    variance (fun τ : (stayRule k).Derivation () => τ.pathStat (stayRule k).unitCharge)
        (P.derivationMeasure ()) =
      P.solvedCharge () * (P.solvedCharge () - 1) *
        (((k : ℝ) - 1) * P.solvedCharge () + 1) := by
  obtain ⟨-, ⟨hφ, -⟩, hU, hvar, -⟩ :=
    P.statistic_moment_system (stayRule k).unitCharge (stayRule k).unitCharge
  have hmean := P.statMean_charge_eq_solvedCharge_apply ()
  rw [hc] at hmean
  have hsys : (1 - P.meanMat) *ᵥ (fun R => variance
      (fun τ : (stayRule k).Derivation R => τ.pathStat (stayRule k).unitCharge)
      (P.derivationMeasure R)) =
      (stayRule k).varSource P.output (stayRule k).unitCharge
        (P.statMean (stayRule k).unitCharge) := by
    rw [hvar, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.one_mulVec]
  have hsum : P.output () true + P.output () false = 1 := by
    have := P.output_isProperLaw.2 ()
    simpa [Fintype.sum_bool] using this
  have hfun : P.statMean (stayRule k).unitCharge = fun _ => P.solvedCharge () :=
    funext fun R => hmean
  rw [hfun] at hφ hsys
  have hφ1 := congrFun hφ ()
  have hs1 := congrFun hsys ()
  have ho : (stayRule k).pricingOutput P.charge P.shares P.solvedCharge = P.output := rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.univ_unit, Finset.sum_singleton,
    PricedGrammar.meanMat_eq, meanMat, ho, Matrix.sub_apply, Matrix.one_apply_eq,
    meanMatrix_apply, Fintype.sum_bool, pricedAvg, varSource, prodCharge, unitCharge, if_true,
    Bool.false_eq_true, if_false, Nat.cast_zero] at hφ1 hs1
  set x := P.solvedCharge ()
  set a := P.output () true
  set b := P.output () false
  set v := variance (fun τ : (stayRule k).Derivation () => τ.pathStat (stayRule k).unitCharge)
    (P.derivationMeasure ())
  have hx : x * (1 - a * k) = 1 := solvedCharge_mul_stayRule k P hc
  have hv : v * (1 - a * k) = a * b * k ^ 2 * x ^ 2 := by
    have hb : b = 1 - a := by linear_combination hsum
    rw [hb] at hs1 ⊢
    linear_combination hs1
  linear_combination (-v + x * (2 * x - 2 - k * x) - x * (x * (1 - a * k) - 1)) * hx + x * hv +
    a * k ^ 2 * x ^ 3 * hsum

/-- **Priced grammars on `stayRule k`**: with `k ≥ 1`, the unit charge prices every share vector,
and every `x > 1` is the solved charge of the rule at some share vector. -/
theorem exists_stayRule (k : ℕ) (hk : 1 ≤ k) :
    (∀ m : (stayRule k).ProdFun, (stayRule k).IsShareVector m →
      ∃ P : (stayRule k).PricedGrammar, P.charge = (stayRule k).unitCharge ∧ P.shares = m) ∧
    ∀ x : ℝ, 1 < x →
      ∃ P : (stayRule k).PricedGrammar, P.charge = (stayRule k).unitCharge ∧
        P.solvedCharge () = x := by
  have hγ : (stayRule k).IsPositiveCharge (stayRule k).unitCharge := fun _ _ => one_pos
  refine ⟨fun m hm => ⟨⟨_, m, _, hγ, hm,
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1
      (stayRule_productive k)⟩, rfl, rfl⟩, fun x hx => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hk1 : (0 : ℝ) ≤ k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set m : (stayRule k).ProdFun := fun _ p =>
    if p then 2 * (x - 1) * (1 + k * x) / (k * x ^ 2) else 2 * ((k - 1) * x + 1) / (k * x ^ 2)
    with hm_def
  have hmt : m () true = 2 * (x - 1) * (1 + k * x) / (k * x ^ 2) := rfl
  have hmf : m () false = 2 * ((k - 1) * x + 1) / (k * x ^ 2) := rfl
  have hsv : (stayRule k).IsShareVector m := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · cases p
      · change 0 < 2 * ((k - 1) * x + 1) / (k * x ^ 2)
        have : 0 < (k - 1) * x + 1 := by nlinarith
        positivity
      · change 0 < 2 * (x - 1) * (1 + k * x) / (k * x ^ 2)
        have : 0 < x - 1 := by linarith
        positivity
    · rw [Fintype.sum_bool, hmt, hmf]
      change _ = ((Fintype.card Bool : ℕ) : ℝ)
      rw [Fintype.card_bool]
      field_simp
      ring
  refine ⟨⟨_, m, fun _ => x, hγ, hsv, fun _ => hx0.le, fun R => ?_⟩, rfl, rfl⟩
  rw [chargedPhiAtShares_apply]
  change ((Fintype.card Bool : ℕ) : ℝ) / _ = x
  rw [Fintype.card_bool, Fintype.sum_bool, hmt, hmf]
  simp only [prodCharge, unitCharge, Fintype.univ_unit, Finset.sum_singleton, if_true,
    Bool.false_eq_true, if_false, Nat.cast_zero, zero_mul, add_zero]
  have h1 : (0 : ℝ) < 1 + k * x := by positivity
  have hk' : (k : ℝ) ≠ 0 := hk0.ne'
  have hx' : x ≠ 0 := hx0.ne'
  field_simp
  rw [show x - 1 + (x * (↑k - 1) + 1) = x * k by ring]
  push_cast
  field_simp

/-- **The size variance on the path rule**: at every priced grammar at the unit charge, the size
of a derivation has variance `Γ̄(Γ̄ − 1)`. -/
theorem variance_size_pathRule (P : pathRule.PricedGrammar)
    (hc : P.charge = pathRule.unitCharge) :
    variance (fun τ : pathRule.Derivation () => τ.pathStat pathRule.unitCharge)
        (P.derivationMeasure ()) =
      P.solvedCharge () * (P.solvedCharge () - 1) := by
  rw [variance_size_stayRule 1 P hc]
  push_cast
  ring

/-- **The relative spread on the path rule stays below one**: at every priced grammar at the
unit charge, the squared relative spread of the size is `1 − 1/Γ̄`, below one. -/
theorem spread_pathRule (P : pathRule.PricedGrammar) (hc : P.charge = pathRule.unitCharge) :
    variance (fun τ : pathRule.Derivation () => τ.pathStat pathRule.unitCharge)
        (P.derivationMeasure ()) / P.solvedCharge () ^ 2 = 1 - 1 / P.solvedCharge () ∧
      variance (fun τ : pathRule.Derivation () => τ.pathStat pathRule.unitCharge)
        (P.derivationMeasure ()) / P.solvedCharge () ^ 2 < 1 := by
  have hx := solvedCharge_pos_stayRule 1 P hc
  have he : variance (fun τ : pathRule.Derivation () => τ.pathStat pathRule.unitCharge)
      (P.derivationMeasure ()) / P.solvedCharge () ^ 2 = 1 - 1 / P.solvedCharge () := by
    rw [variance_size_pathRule P hc]
    field_simp
  refine ⟨he, ?_⟩
  rw [he]
  have : 0 < 1 / P.solvedCharge () := by positivity
  linarith

/-- **The size variance on the branching rule**: at every priced grammar at the unit charge, the
size of a derivation has variance `Γ̄(Γ̄² − 1)`. -/
theorem variance_size_splitRule (P : splitRule.PricedGrammar)
    (hc : P.charge = splitRule.unitCharge) :
    variance (fun τ : splitRule.Derivation () => τ.pathStat splitRule.unitCharge)
        (P.derivationMeasure ()) =
      P.solvedCharge () * (P.solvedCharge () ^ 2 - 1) := by
  rw [variance_size_stayRule 2 P hc]
  push_cast
  ring

/-- **The relative spread on the branching rule is unbounded**: at every priced grammar at the
unit charge the squared relative spread of the size is `Γ̄ − 1/Γ̄`, and for every bound `B` some
share vector at the unit charge takes it above `B`. -/
theorem spread_splitRule :
    (∀ P : splitRule.PricedGrammar, P.charge = splitRule.unitCharge →
      variance (fun τ : splitRule.Derivation () => τ.pathStat splitRule.unitCharge)
          (P.derivationMeasure ()) / P.solvedCharge () ^ 2 =
        P.solvedCharge () - 1 / P.solvedCharge ()) ∧
    ∀ B : ℝ, ∃ P : splitRule.PricedGrammar, P.charge = splitRule.unitCharge ∧
      B < variance (fun τ : splitRule.Derivation () => τ.pathStat splitRule.unitCharge)
          (P.derivationMeasure ()) / P.solvedCharge () ^ 2 := by
  have he : ∀ P : splitRule.PricedGrammar, P.charge = splitRule.unitCharge →
      variance (fun τ : splitRule.Derivation () => τ.pathStat splitRule.unitCharge)
          (P.derivationMeasure ()) / P.solvedCharge () ^ 2 =
        P.solvedCharge () - 1 / P.solvedCharge () := fun P hc => by
    have hx := solvedCharge_pos_stayRule 2 P hc
    rw [variance_size_splitRule P hc]
    field_simp
  refine ⟨he, fun B => ?_⟩
  obtain ⟨P, hc, hP⟩ :=
    (exists_stayRule 2 (by norm_num)).2 (max B 0 + 2) (by linarith [le_max_right B 0])
  refine ⟨P, hc, ?_⟩
  rw [he P hc, hP]
  have h1 : 1 / (max B 0 + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [le_max_right B 0]
  linarith [le_max_left B 0]

end PathRuleSpreadWitness

end PricedGrammars
