/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampBudgetStages
public import PricedGrammars.Witness.SelfLoopTailWitness
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The `SelfLoopTailWitness` grammar along the sweep over a repeat measure

A run draws in stages; a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats. This file reads one
witness statement at every repeat measure: on the grammar `s → a | ⟨A⟩`, `A → ⟨A⟩ | b`
(`SelfLoopTailWitness.skeleton`: a short exit and the cyclic component `{A}`) at a proper, strictly
positive, subcritical base, every probability law agreeing with the base within the components of
the size truncated at `2` is the law of a pricing at a share vector, at every positive charge; the
ramp over any repeat measure truncated at `2` is such a law (`Ramp.isMember_minimizer`). The grammar
inhabits the cyclic case of the truncated-ramp pricing theorem of `RampProjectionPricing`: a cyclic
component is reachable from the start, and at the small frontier `2` the ramp is still a pricing.

## Main results

* `RampWitnesses.exists_pricing_eq_of_isMember_two` — on the `SelfLoopTailWitness` grammar, at a
  proper, strictly positive, subcritical base, every probability law that is a member of the
  family truncated at `2` is the law of a pricing at a share vector, at every positive charge.
* `RampWitnesses.exists_pricing_eq_truncatedProjection_two` — the ramp over every repeat measure
  truncated at `2`, at every history, stage and strength, is, at a proper, strictly positive,
  subcritical base, the law of a pricing at every positive charge; the start reaches a cyclic
  component (`SelfLoopTailWitness.not_isAcyclicBelow_zero`).

## Modeling decisions

* **The `SelfLoopTailWitness` grammar's facts are used by name**: its derivations, one of each size
  `n ≥ 1`, and its cyclic component reached from the start.
* **The pricing on the `SelfLoopTailWitness` grammar.** A member of the family truncated at `2` has
  one factor at size `1` and one from size `2` on; the rows naming it are the base's at `A` and,
  at the start, the member's masses of the derivations through each start production; the share
  vector is the one the chart reads off these rows at the given charge (`ChargedChartBijection`).
* **Laws named, not built.** The ramp is named by an extremal property of the family of the
  base; the pricing is installed through a share vector.

## Scope

* Both statements are about one witness grammar, at every proper, strictly positive,
  subcritical base.
* That a run's frontier on the `SelfLoopTailWitness` grammar is `2` for some budget and tolerance is
  not stated; the pricing statement is about the ramp truncated at `2` whatever the run chooses.
* No size floor and no statement about the stage laws of a run is made in this module.

## Tags

witness, cyclic component, repeat measure, truncated ramp, pricing, share vector
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RampWitnesses

open Skeleton DerivationLaw ClassInvariantLaw Occupancy StageClock Ramp

/-! ### The `SelfLoopTailWitness` grammar at the frontier `2` -/

section SelfLoopTail

open SelfLoopTailWitness

/-- **A member of the family truncated at `2` is a pricing on the `SelfLoopTailWitness` grammar.**
At every proper, strictly positive, subcritical base, every probability law that agrees with the
base within the components of the size truncated at `2` is, at every positive charge, the law of
the pricing at a share vector. Its ratio against the base is one value at size `1` and one value
from size `2` on; the rows naming it are the base's at `A` and, at the start, the law's masses of
the derivations through each start production; the share vector is the one the chart reads off
these rows. -/
theorem exists_pricing_eq_of_isMember_two (P : skeleton.ProdFun)
    (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    (Q : ProbabilityMeasure (skeleton.Derivation 0))
    (hQ : ClassInvariantLaw.IsMember (Pm : Measure (skeleton.Derivation 0))
      (truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 2) (Q : Measure _))
    (γ : skeleton.ProdFun) (hγ : skeleton.IsPositiveCharge γ) :
    ∃ m : skeleton.ProdFun, skeleton.IsShareVector m ∧
      ∃ hm : skeleton.IsProperLaw (skeleton.chart γ m),
        skeleton.derivationMeasure (skeleton.chart γ m) hm 0 =
          (Q : Measure (skeleton.Derivation 0)) := by
  set cls := truncatedSize (nodeCount : skeleton.Derivation 0 → ℕ) 2 with hcls
  set Q₂ : Measure (skeleton.Derivation 0) := ↑Q with hQ₂def
  obtain ⟨f, hfpos, hZ, hQ₂⟩ := hQ
  set Z := ClassInvariantLaw.classNormalizer (Pm : Measure (skeleton.Derivation 0)) cls f with hZdef
  have hZ0 : Z ≠ 0 := classNormalizer_ne_zero _ _ hfpos
  set g : ℕ∞ → ℝ := fun c => (Z⁻¹ * (f c : ℝ≥0∞)).toReal with hgdef
  have hgpos : ∀ c, 0 < g c := fun c =>
    ENNReal.toReal_pos (mul_ne_zero (ENNReal.inv_ne_zero.2 hZ)
      (ENNReal.coe_ne_zero.2 (hfpos c).ne'))
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hZ0) ENNReal.coe_ne_top)
  have hPmpt : ∀ τ, ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal = τ.prob P := fun τ => by
    rw [hPm, RootConditioning.derivationMeasure_singleton skeleton hPp hPsub,
      ENNReal.toReal_ofReal (RootConditioning.prob_pos hPpos τ).le]
  have hpt : ∀ τ, (Q₂ {τ}).toReal = g (cls τ) * τ.prob P := fun τ => by
    rw [hQ₂, ClassInvariantLaw.factorLaw_singleton, ← mul_assoc, ENNReal.toReal_mul, hPmpt]
  have hcls0 : cls (tailDeriv 0) = 1 := by
    rw [hcls, truncatedSize_eq, nodeCount_tailDeriv]
    norm_num
  have hclsS : ∀ k, cls (tailDeriv (k + 1)) = 2 := fun k => by
    rw [hcls, truncatedSize_eq, nodeCount_tailDeriv, min_eq_right]
    exact_mod_cast (show 2 ≤ k + 1 + 1 by omega)
  have hcompl : cls ⁻¹' {2} = {tailDeriv 0}ᶜ := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
    constructor
    · rintro h rfl
      rw [hcls0] at h
      exact absurd h (by decide)
    · intro h
      obtain ⟨n, rfl⟩ : ∃ n, τ = tailDeriv n := ⟨_, eq_tailDeriv τ⟩
      cases n with
      | zero => exact absurd rfl h
      | succ k => exact hclsS k
  have hP0 := hPp.2 0
  rw [Fin.sum_univ_two] at hP0
  set a := (Q₂ {tailDeriv 0}).toReal with ha
  set b := (Q₂ {tailDeriv 0}ᶜ).toReal with hb
  have hab : a + b = 1 := by
    have huniv : Q₂ {tailDeriv 0} + Q₂ {tailDeriv 0}ᶜ = 1 := by
      rw [measure_add_measure_compl (measurableSet_singleton _)]
      exact measure_univ
    have := congrArg ENNReal.toReal huniv
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  have ha' : a = g 1 * P 0 0 := by
    rw [ha, hpt, hcls0, prob_tailDeriv_zero]
  have hb' : b = g 2 * P 0 1 := by
    rw [hb, ← hcompl, hQ₂, ClassInvariantLaw.factorLaw_preimage_singleton, hcompl, ← mul_assoc,
        ENNReal.toReal_mul,
      prob_compl_eq_one_sub (measurableSet_singleton _),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hPmpt,
      prob_tailDeriv_zero, show 1 - P 0 0 = P 0 1 by linarith]
  set Q' : skeleton.ProdFun := fun R e =>
    if R = 0 then (if e = 0 then a else b) else P R e with hQ'def
  have hQ'1 : ∀ e : skeleton.Production 1, Q' 1 e = P 1 e := fun e => by simp [hQ'def]
  have hQ'00 : Q' 0 0 = a := by simp [hQ'def]
  have hQ'01 : Q' 0 1 = b := by simp [hQ'def]
  have hQ'pos : skeleton.IsPositiveLaw Q' := fun R e => by
    fin_cases R
    · change 0 < Q' 0 e
      fin_cases e
      · rw [show ((⟨0, by decide⟩ : Fin 2) : skeleton.Production 0) = 0 from rfl, hQ'00, ha']
        exact mul_pos (hgpos 1) (hPpos 0 0)
      · rw [show ((⟨1, by decide⟩ : Fin 2) : skeleton.Production 0) = 1 from rfl, hQ'01, hb']
        exact mul_pos (hgpos 2) (hPpos 0 1)
    · change 0 < Q' 1 e
      rw [hQ'1]
      exact hPpos 1 e
  have hQ'p : skeleton.IsProperLaw Q' := by
    refine ⟨fun R e => (hQ'pos R e).le, fun R => ?_⟩
    fin_cases R
    · change ∑ e : Fin 2, Q' 0 e = 1
      rw [Fin.sum_univ_two, hQ'00, hQ'01, hab]
    · change ∑ e : Fin 2, Q' 1 e = 1
      rw [Fin.sum_univ_two, hQ'1, hQ'1]
      have := hPp.2 1
      rwa [Fin.sum_univ_two] at this
  have hQ'sub := isSubcriticalLaw_of_isPositiveLaw Q' hQ'p hQ'pos
  have hQ'pt : ∀ τ, τ.prob Q' = g (cls τ) * τ.prob P := fun τ => by
    obtain ⟨n, rfl⟩ : ∃ n, τ = tailDeriv n := ⟨_, eq_tailDeriv τ⟩
    cases n with
    | zero =>
      rw [prob_tailDeriv_zero, prob_tailDeriv_zero, hQ'00, hcls0, ha']
    | succ k =>
      rw [prob_tailDeriv_succ, prob_tailDeriv_succ, hQ'01, hQ'1, hQ'1, hclsS, hb']
      ring
  have hlaw : ∀ (R' : skeleton.ProdFun) (h : skeleton.IsProperLaw R'), R' = Q' →
      skeleton.derivationMeasure R' h 0 = Q₂ := by
    rintro _ h rfl
    refine Measure.ext_of_singleton fun τ => ?_
    rw [RootConditioning.derivationMeasure_singleton skeleton h hQ'sub, hQ'pt,
      ← hpt, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hchart : skeleton.chart γ (skeleton.chartInv γ Q') = Q' :=
    ChargedChartBijection.chart_chartInv hγ hQ'p hQ'pos hQ'sub
  exact ⟨skeleton.chartInv γ Q',
    ChargedChartBijection.isShareVector_chartInv hγ hQ'p hQ'pos hQ'sub,
    by rw [hchart]; exact hQ'p, hlaw _ _ hchart⟩

/-- **The ramp over any repeat measure truncated at `2` is a pricing on the `SelfLoopTailWitness`
grammar.** At every proper, strictly positive, subcritical base, every repeat measure, history,
stage draw count and strength, at every positive charge, the ramp onto the family truncated at `2`
is the law of the pricing at a share vector. -/
theorem exists_pricing_eq_truncatedProjection_two (P : skeleton.ProdFun)
    (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {κ : Type*} (hist : DrawFamily (skeleton.Derivation 0) κ) (nj : ℕ)
    (R : RepeatMeasure (skeleton.Derivation 0)) (lam : ℝ≥0) (γ : skeleton.ProdFun)
    (hγ : skeleton.IsPositiveCharge γ) :
    ∃ m : skeleton.ProdFun, skeleton.IsShareVector m ∧
      ∃ hm : skeleton.IsProperLaw (skeleton.chart γ m),
        skeleton.derivationMeasure (skeleton.chart γ m) hm 0 =
          (truncatedProjection Pm nodeCount 2 R hist nj lam :
            Measure (skeleton.Derivation 0)) :=
  exists_pricing_eq_of_isMember_two P hPp hPpos hPsub Pm hPm _
    (isMember_minimizer Pm _ R hist nj lam) γ hγ

end SelfLoopTail

end RampWitnesses

end PricedGrammars
