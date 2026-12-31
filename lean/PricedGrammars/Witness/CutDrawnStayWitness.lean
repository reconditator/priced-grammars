/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.Estimation.CorpusCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.DerivationLaw.Moments.CutDrawnRechart
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# A two-rule skeleton where the cut triple does not price the law it draws

On the skeleton `A → ⟨A⟩⟨T⟩ | a`, `T → t₁ | t₂` the component of `A` is `{A}`, so the cut deletes
the reference to `T` from the branching production. This file prices the cut skeleton at the frozen
charge `1/2` on the branching production and `1` elsewhere, with equal shares, and compares the cut
triple with what its own output rows carry on the full skeleton.

## Main results

* `CutDrawnStayWitness.exists_cutPricing` — the cut pricing at that charge and equal shares exists.
* `CutDrawnStayWitness.solvedCharge_eq` — its solved-charge vector, in closed form.

At every such cut pricing:

* `CutDrawnStayWitness.drawn_solvedCharge_false`, `CutDrawnStayWitness.drawn_solvedCharge_true`
  — the cut solved charges `1` and `(1 + √17)/4`.
* `CutDrawnStayWitness.drawn_abs_output_sub_lt`,
  `CutDrawnStayWitness.drawn_abs_prodSolvedCharge_sub_lt` — the probability of the branching
  production and the solved charge through it read `0.3596` and `1.7808`.
* `CutDrawnStayWitness.drawn_abs_statMean_sub_lt`, `CutDrawnStayWitness.drawn_abs_condStat_sub_lt`
  — the cut law's mean accumulated charge and conditional accumulated charge read `1.8423` and
  `3.3423`.
* `CutDrawnStayWitness.drawn_rechartChargedLfp_false`,
  `CutDrawnStayWitness.drawn_abs_rechartChargedLfp_true_sub_lt`,
  `CutDrawnStayWitness.drawn_abs_rechart_true_true_sub_lt`,
  `CutDrawnStayWitness.drawn_abs_rechart_true_false_sub_lt` — the re-charted solved charge is `1`
  at `T` and reads `1.8423` at `A`; the re-chart at `A` reads `(1.3048, 0.6952)`.
* `CutDrawnStayWitness.drawn_statMean_ne_solvedCharge`,
  `CutDrawnStayWitness.drawn_condStat_ne_prodSolvedCharge`,
  `CutDrawnStayWitness.drawn_rechart_true_true_ne_one` — the three separations that make the cut
  triple fail to price the cut law.

## Modeling decisions

* **The charge is data.** The charge `1/2` on the branching production is read as a frozen number,
  not as the output of any procedure.
* **Every cut pricing with that charge and those shares is covered.** The solved-charge vector is
  determined by the charge and the shares, so the statement quantifies over all of them.

## Scope

This is one concrete two-rule skeleton, a labelled witness that the cut triple is not the pricing
of the law it draws: the general identity
`CutDrawnRechart.rechartChargedLfp_eq_expectedCharge` (the re-charted solved charge is
the cut law's accumulated charge) cannot be read with the cut solved charge in place of the
re-charted one. Nothing general is claimed here.

## Tags

witness, cut skeleton, cut law, re-chart, skeleton
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace CutDrawnStayWitness

open PricedGrammars.Skeleton

/-- **The witness skeleton**: two rules `A` (`true`) and `T` (`false`), two productions each;
`A → ⟨A⟩⟨T⟩` (production `true`) references both rules once, and the three other productions are
terminal. -/
def stayGraph : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p _ := if R = true ∧ p = true then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The frozen charge** on the witness skeleton: `1/2` on the branching production of `A`, `1` on
every other production. -/
noncomputable def stayCharge : stayGraph.ProdFun :=
  fun (R : Bool) (p : Bool) => if R = true ∧ p = true then 1 / 2 else 1

/-- The frozen charge is positive on every production of the witness skeleton. -/
lemma stayCharge_pos : stayGraph.IsPositiveCharge stayCharge := by
  intro R p
  cases R <;> cases p <;> norm_num [stayCharge]

/-- In the witness skeleton the rule `T` references no rule. -/
private lemma norefs (S : Bool) : ¬ Condensation.Refs stayGraph false S := by
  rintro ⟨p, hp⟩
  exact hp rfl

/-- In the witness skeleton `T` reaches no rule. -/
private lemma noreach (T : Bool) : ¬ Condensation.ReachByStep stayGraph false T := by
  intro h
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 h
  exact norefs b hb

/-- **Each rule of the witness skeleton is its own component**: neither rule is on a cycle through
the other. -/
lemma mem_component_iff (R S : Bool) : S ∈ Condensation.component stayGraph R ↔ S = R := by
  rw [Condensation.mem_component_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · cases S with
      | false => exact absurd h2 (noreach R)
      | true =>
          cases R with
          | false => exact absurd h1 (noreach true)
          | true => rfl
  · exact Or.inl

/-- The multiplicities of the witness skeleton. -/
lemma stay_mult (R p S : Bool) :
    stayGraph.mult R p S = if R = true ∧ p = true then 1 else 0 := rfl

/-- **What the cut deletes from the witness skeleton**: the reference from `A`'s branching
production to `T`. -/
lemma cut_mult (R p S : Bool) :
    (Condensation.cutGraph stayGraph).mult R p S =
      if R = true ∧ p = true ∧ S = true then 1 else 0 := by
  by_cases hS : S ∈ Condensation.component stayGraph R
  · rw [Condensation.cutGraph_mult_of_mem stayGraph p hS]
    rw [mem_component_iff] at hS
    subst hS
    cases S <;> cases p <;> simp [stayGraph]
  · rw [Condensation.cutGraph_mult_of_not_mem stayGraph p hS]
    rw [mem_component_iff] at hS
    cases R <;> cases S <;> simp_all

/-- **The production charges of the cut of the witness skeleton** at the frozen charge: the
branching production of `A` carries `1/2` plus the state at `A`, every other production carries `1`.
-/
lemma cut_prodChargeFun (x : Bool → ℝ) (R p : Bool) :
    (Condensation.cutGraph stayGraph).prodChargeFun stayCharge x R p
      = if R = true ∧ p = true then 1 / 2 + x true else 1 := by
  have hdef : (Condensation.cutGraph stayGraph).prodChargeFun stayCharge x R p
      = stayCharge R p + ∑ S, (((Condensation.cutGraph stayGraph).mult R p S : ℕ) : ℝ) * x S := rfl
  rw [hdef, Fintype.sum_bool, cut_mult, cut_mult]
  cases R <;> cases p <;> norm_num [stayCharge]

/-- **The production charges of the full witness skeleton** at the frozen charge: the branching
production of `A` carries `1/2` plus the state at both rules, every other production carries `1`. -/
lemma full_prodChargeFun (x : Bool → ℝ) (R p : Bool) :
    stayGraph.prodChargeFun stayCharge x R p
      = if R = true ∧ p = true then 1 / 2 + x true + x false else 1 := by
  have hdef : stayGraph.prodChargeFun stayCharge x R p
      = stayCharge R p + ∑ S, ((stayGraph.mult R p S : ℕ) : ℝ) * x S := rfl
  rw [hdef, Fintype.sum_bool, stay_mult, stay_mult]
  cases R <;> cases p <;> (norm_num [stayCharge]; try ring)

/-- **The cut solved-charge vector of the witness**: `1` at `T` and `(1 + √17)/4` at `A`. -/
noncomputable def staySolvedCharge : Bool → ℝ :=
  fun R => if R = true then (1 + Real.sqrt 17) / 4 else 1

/-- The square of `√17`. -/
private lemma sq_sqrt17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

/-- A lower bound on `√17`. -/
private lemma sqrt17_lb : (4.1231056 : ℝ) < Real.sqrt 17 := by
  nlinarith [sq_sqrt17, Real.sqrt_nonneg (17 : ℝ)]

/-- An upper bound on `√17`. -/
private lemma sqrt17_ub : Real.sqrt 17 < 4.1231057 := by
  nlinarith [sq_sqrt17, Real.sqrt_nonneg (17 : ℝ)]

/-- The cut solved charge of the witness at `A` is positive. -/
private lemma stayWeight_true_pos : 0 < staySolvedCharge true := by
  rw [staySolvedCharge, if_pos rfl]
  nlinarith [sqrt17_lb]

/-- **The cut solved-charge vector is a nonnegative charged fixed point** of the cut of the witness
skeleton at the frozen charge and equal shares. -/
lemma isNonnegFixedPoint_staySolvedCharge :
    (Condensation.cutGraph stayGraph).IsNonnegFixedPoint stayCharge
      (Condensation.cutGraph stayGraph).equalShares staySolvedCharge := by
  have hpos := stayWeight_true_pos
  have hdef : ∀ R : Bool, (Condensation.cutGraph stayGraph).chargedPhiAtShares stayCharge
      (Condensation.cutGraph stayGraph).equalShares staySolvedCharge R
      = (2 : ℝ) / ∑ p : Bool, (1 : ℝ) *
          ((Condensation.cutGraph stayGraph).prodChargeFun stayCharge
              staySolvedCharge R p)⁻¹ :=
    fun _ => rfl
  have hW : staySolvedCharge true = (1 + Real.sqrt 17) / 4 := if_pos rfl
  have hWf : staySolvedCharge false = 1 := rfl
  refine ⟨fun R => ?_, fun R => ?_⟩
  · cases R
    · rw [hWf]; norm_num
    · exact hpos.le
  · cases R with
    | false =>
        rw [hdef, Fintype.sum_bool, cut_prodChargeFun, cut_prodChargeFun, hWf]
        norm_num
    | true =>
        rw [hdef, Fintype.sum_bool, cut_prodChargeFun, cut_prodChargeFun]
        have hs := sq_sqrt17
        have hlb := sqrt17_lb
        rw [if_pos ⟨rfl, rfl⟩, if_neg (by simp), hW]
        have h2 : (1 : ℝ) / 2 + (1 + Real.sqrt 17) / 4 ≠ 0 := by positivity
        field_simp
        nlinarith [hs, hlb]

/-- **The cut pricing of the witness**: the frozen charge, equal shares and the cut solved charge
vector. -/
noncomputable def stayCutPricing : stayGraph.CutPricing where
  charge := stayCharge
  shares := (Condensation.cutGraph stayGraph).equalShares
  solvedCharge := staySolvedCharge
  charge_pos := stayCharge_pos
  isShareVector := Skeleton.isShareVector_equalShares
  isFixedPoint := isNonnegFixedPoint_staySolvedCharge

/-- **The cut pricing of the witness exists** at the frozen charge with equal shares. -/
theorem exists_cutPricing :
    ∃ cp : stayGraph.CutPricing, cp.charge = stayCharge ∧
      cp.shares = (Condensation.cutGraph stayGraph).equalShares :=
  ⟨stayCutPricing, rfl, rfl⟩

/-- **The cut solved charge is determined by the charge and the shares**: every cut pricing of the
witness at the frozen charge with equal shares carries the closed-form solved-charge vector. -/
theorem solvedCharge_eq {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) : cp.solvedCharge
        = staySolvedCharge := by
  rw [← ChargedLfp.chargedLfp_eq_solvedCharge (Condensation.cutGraph
      stayGraph) cp, hc, hm]
  exact ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
    (G := Condensation.cutGraph stayGraph) stayCharge_pos
    Skeleton.isShareVector_equalShares.1 isNonnegFixedPoint_staySolvedCharge

/-- The out-degree of every rule of the cut of the witness skeleton is two. -/
private lemma cut_n (R : Bool) : (((Condensation.cutGraph stayGraph).n R : ℕ) : ℝ) = 2 := by
  norm_num [show (Condensation.cutGraph stayGraph).n R = 2 from rfl]

/-- **The rows the cut pricing outputs**, in closed form. Here the cut pricing is one of the witness
skeleton at the frozen charge and equal shares. -/
theorem output_eq {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) (R p : Bool) :
    cp.output R p =
      if R = true then
        (if p = true then (7 - Real.sqrt 17) / 8 else (1 + Real.sqrt 17) / 8)
      else 1 / 2 := by
  have hW := solvedCharge_eq hc hm
  have hs := sq_sqrt17
  have hlb := sqrt17_lb
  have hdef : cp.output R p
      = cp.shares R p * cp.solvedCharge R /
        ((((Condensation.cutGraph stayGraph).n R : ℕ) : ℝ)
          * (Condensation.cutGraph stayGraph).prodChargeFun cp.charge
              cp.solvedCharge R p) := rfl
  rw [hdef, hc, hm, hW, cut_prodChargeFun, cut_n]
  have hWt : staySolvedCharge true = (1 + Real.sqrt 17) / 4 := if_pos rfl
  have hWf : staySolvedCharge false = 1 := rfl
  have hden : (1 : ℝ) / 2 + staySolvedCharge true ≠ 0 := by rw [hWt]; positivity
  have hsh : ∀ T q : Bool, (Condensation.cutGraph stayGraph).equalShares T q = 1 := fun _ _ => rfl
  cases R with
  | false =>
      cases p <;> rw [if_neg (by simp), if_neg (by simp), hsh, hWf] <;> norm_num
  | true =>
      cases p with
      | false =>
          rw [if_neg (by simp), if_pos rfl, if_neg (by simp), hsh, hWt]
          ring
      | true =>
          rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, hsh, hWt]
          rw [show (1 : ℝ) / 2 + (1 + Real.sqrt 17) / 4 = (3 + Real.sqrt 17) / 4 by ring, one_mul,
            div_eq_div_iff (by positivity) (by norm_num)]
          nlinarith [hs, hlb]

/-- The probability of the branching production. Here the cut pricing is one of the witness skeleton
at the frozen charge and equal shares. -/
private lemma output_tt {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    cp.output true true = (7 - Real.sqrt 17) / 8 := by rw [output_eq hc hm]; norm_num

/-- The probability of the terminal production of `A`. Here the cut pricing is one of the witness
skeleton at the frozen charge and equal shares. -/
private lemma output_tf {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    cp.output true false = (1 + Real.sqrt 17) / 8 := by rw [output_eq hc hm]; norm_num

/-- The productions of `T` have probability `1/2` each, at the charge `stayCharge` and the equal
shares of the cut skeleton. -/
private lemma output_f {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) (p : Bool) :
    cp.output false p = 1 / 2 := by rw [output_eq hc hm]; norm_num

/-- The production charge of the branching production on the full witness skeleton at the frozen
charge. -/
private lemma fpw_tt (x : Bool → ℝ) :
    stayGraph.prodChargeFun stayCharge x true true = 1 / 2 + x true + x false := by
  rw [full_prodChargeFun]; norm_num

/-- The production charge of the terminal production of `A` on the full witness skeleton at the
frozen charge. -/
private lemma fpw_tf (x : Bool → ℝ) : stayGraph.prodChargeFun stayCharge x true false = 1 := by
  rw [full_prodChargeFun]; norm_num

/-- The production charges of `T` on the full witness skeleton at the frozen charge. -/
private lemma fpw_f (x : Bool → ℝ) (p : Bool) :
    stayGraph.prodChargeFun stayCharge x false p = 1 := by
  rw [full_prodChargeFun]; norm_num

/-- The production charge of the branching production on the cut of the witness skeleton at the
frozen charge. -/
private lemma cpw_tt (x : Bool → ℝ) :
    (Condensation.cutGraph stayGraph).prodChargeFun stayCharge x true true = 1 / 2
        + x true := by
  rw [cut_prodChargeFun]; norm_num

/-- **The accumulated frozen charge of the cut law of the witness**: `1` at `T` and `(3√17 − 5)/4`
at `A`. -/
noncomputable def stayDrawnExpectedCharge : Bool → ℝ :=
  fun R => if R = true then (3 * Real.sqrt 17 - 5) / 4 else 1

/-- A sum over the productions of a rule of the witness skeleton is the sum of its two values. -/
private lemma sum_production {R : Bool} (f : Bool → ℝ) :
    (∑ p : stayGraph.Production R, f p) = f true + f false := by
  change ∑ p : Bool, f p = f true + f false
  exact Fintype.sum_bool f

/-- The charge the cut law spends at a rule. Here the cut pricing is one of the witness skeleton at
the frozen charge and equal shares. -/
private lemma drawn_chargePerNode {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) (R : Bool) :
    stayGraph.chargePerNode stayCharge cp.drawnRows R
      = if R = true then (9 + Real.sqrt 17) / 16 else 1 := by
  have h : stayGraph.chargePerNode stayCharge cp.drawnRows R
      = cp.output R true * stayCharge R true + cp.output R false * stayCharge R false :=
    sum_production (fun p => cp.output R p * stayCharge R p)
  rw [h, output_eq hc hm, output_eq hc hm]
  cases R <;> (norm_num [stayCharge]; try ring)

/-- The mean matrix of the cut law on the full skeleton. Here the cut pricing is one of the witness
skeleton at the frozen charge and equal shares. -/
private lemma drawn_meanMatrix {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) (R S : Bool) :
    stayGraph.meanMatrix cp.drawnRows R S = if R = true then (7 - Real.sqrt 17) / 8 else 0 := by
  have h : stayGraph.meanMatrix cp.drawnRows R S
      = cp.output R true * ((stayGraph.mult R true S : ℕ) : ℝ)
        + cp.output R false * ((stayGraph.mult R false S : ℕ) : ℝ) :=
    sum_production (fun p => cp.output R p * ((stayGraph.mult R p S : ℕ) : ℝ))
  rw [h, output_eq hc hm, output_eq hc hm, stay_mult, stay_mult]
  cases R <;> norm_num

/-- **The accumulated frozen charge of the cut law, in closed form.** Here the cut pricing is one of
the witness skeleton at the frozen charge and equal shares. -/
theorem expectedCharge_eq {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    stayGraph.expectedCharge stayCharge cp.drawnRows = stayDrawnExpectedCharge := by
  have hsub := CutPricing.isSubcriticalLaw_drawnRows cp
  have hsub' : spectralRadius ℂ ((stayGraph.meanMatrix cp.drawnRows).map Complex.ofReal) < 1 := hsub
  have hs := sq_sqrt17
  refine (Matrix.eq_neumannSolve_of_spectralRadius_lt_one hsub' ?_).symm
  funext R
  have hmv : (stayGraph.meanMatrix cp.drawnRows *ᵥ stayDrawnExpectedCharge) R
      = ∑ S : Bool, stayGraph.meanMatrix cp.drawnRows R S * stayDrawnExpectedCharge S :=
    Matrix.mulVec_apply_eq_sum _ _ R
  rw [Pi.add_apply, hmv, Fintype.sum_bool, drawn_chargePerNode hc hm, drawn_meanMatrix hc hm,
    drawn_meanMatrix hc hm]
  cases R with
  | false => norm_num [stayDrawnExpectedCharge]
  | true =>
      have h1 : stayDrawnExpectedCharge true = (3 * Real.sqrt 17 - 5) / 4 := if_pos rfl
      have h0 : stayDrawnExpectedCharge false = 1 := rfl
      rw [if_pos rfl, if_pos rfl, h1, h0]
      nlinarith [hs]

/-- **The re-charted solved charge**, in closed form. Here the cut pricing is one of the witness
skeleton at the frozen charge and equal shares. -/
theorem rechartChargedLfp_eq {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    CutPricing.rechartChargedLfp (G := stayGraph) stayCharge cp = stayDrawnExpectedCharge :=
  (CutDrawnRechart.rechartChargedLfp_eq_expectedCharge cp
      stayCharge_pos).trans
    (expectedCharge_eq hc hm)

/-- **The mean accumulated frozen charge of the cut law**, in closed form. Here the cut pricing is
one of the witness skeleton at the frozen charge and equal shares. -/
theorem statMean_eq {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) (R : Bool) :
    stayGraph.statMean cp.drawnRows cp.drawnRows_isProperLaw stayCharge R
        = stayDrawnExpectedCharge R :=
  (CutDrawnRechart.statMean_eq_rechartChargedLfp cp stayCharge_pos R).trans
    (congrFun (rechartChargedLfp_eq hc hm) R)

/-- **The conditional accumulated frozen charge of the cut law**, in closed form. Here the cut
pricing is one of the witness skeleton at the frozen charge and equal shares. -/
theorem condStat_eq {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) (R p : Bool) :
    stayGraph.condStat cp.drawnRows cp.drawnRows_isProperLaw stayCharge R p
      = if R = true ∧ p = true then
          1 / 2 + stayDrawnExpectedCharge true + stayDrawnExpectedCharge false else 1 := by
  have hy : stayGraph.statMean cp.drawnRows cp.drawnRows_isProperLaw stayCharge
      = stayDrawnExpectedCharge := funext (statMean_eq hc hm)
  have h : stayGraph.condStat cp.drawnRows cp.drawnRows_isProperLaw stayCharge R p
      = stayGraph.prodChargeFun stayCharge
          (stayGraph.statMean cp.drawnRows cp.drawnRows_isProperLaw stayCharge) R p := rfl
  rw [h, hy, full_prodChargeFun]

/-- **The re-chart of the drawn rows at the frozen charge**, in closed form. Here the cut pricing is
one of the witness skeleton at the frozen charge and equal shares. -/
theorem rechart_eq {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) (R p : Bool) :
    CutPricing.rechart (G := stayGraph) stayCharge cp R p =
      if R = true then
        (if p = true then (25 - Real.sqrt 17) / 16 else (7 + Real.sqrt 17) / 16)
      else 1 := by
  have hs := sq_sqrt17
  have hlb := sqrt17_lb
  have hdw := expectedCharge_eq hc hm
  have hdpw : stayGraph.prodChargeAtExpected stayCharge cp.drawnRows R p
      = stayGraph.prodChargeFun stayCharge (stayGraph.expectedCharge stayCharge
          cp.drawnRows) R p := rfl
  have hdef : CutPricing.rechart (G := stayGraph) stayCharge cp R p
      = (((stayGraph.n R : ℕ) : ℝ) * cp.drawnRows R p
          * stayGraph.prodChargeAtExpected stayCharge cp.drawnRows R p)
        / stayGraph.expectedCharge stayCharge cp.drawnRows R := stayGraph.chartInv_apply _ _ R p
  have hout : cp.drawnRows R p = cp.output R p := rfl
  have hn : ((stayGraph.n R : ℕ) : ℝ) = 2 := by
    norm_num [show stayGraph.n R = 2 from rfl]
  have hyt : stayDrawnExpectedCharge true = (3 * Real.sqrt 17 - 5) / 4 := if_pos rfl
  have hyf : stayDrawnExpectedCharge false = 1 := rfl
  have hden : (3 : ℝ) * Real.sqrt 17 - 5 ≠ 0 := by nlinarith [hlb]
  rw [hdef, hdpw, hdw, hn, hout]
  cases R with
  | false =>
      rw [output_f hc hm, fpw_f, hyf, if_neg (by simp)]
      norm_num
  | true =>
      cases p with
      | false =>
          rw [output_tf hc hm, fpw_tf, hyt, if_pos rfl, if_neg (by simp),
            div_eq_div_iff (by nlinarith [hlb]) (by norm_num : (16 : ℝ) ≠ 0)]
          nlinarith [hs]
      | true =>
          rw [output_tt hc hm, fpw_tt, hyt, hyf, if_pos rfl, if_pos rfl,
            div_eq_div_iff (by nlinarith [hlb]) (by norm_num : (16 : ℝ) ≠ 0)]
          nlinarith [hs]

/-- The solved charge through the branching production at a cut pricing of the witness at the frozen
charge and equal shares, in closed form. -/
private lemma prodSolvedCharge_tt {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    cp.prodSolvedCharge true true = 1 / 2 + (1 + Real.sqrt 17) / 4 := by
  have hd : cp.prodSolvedCharge true true
      = (Condensation.cutGraph stayGraph).prodChargeFun cp.charge cp.solvedCharge
          true true := rfl
  rw [hd, hc, solvedCharge_eq hc hm, cpw_tt, show staySolvedCharge true =
    (1 + Real.sqrt 17) / 4 from if_pos rfl]

/-- The mean accumulated frozen charge from `A` under the cut law, in closed form. Here the cut
pricing is one of the witness skeleton at the frozen charge and equal shares. -/
private lemma statMean_t {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    stayGraph.statMean cp.drawnRows cp.drawnRows_isProperLaw stayCharge true
      = (3 * Real.sqrt 17 - 5) / 4 := by
  rw [statMean_eq hc hm]; exact if_pos rfl

/-- The conditional accumulated charge at the branching production under the cut law, in closed
form. Here the cut pricing is one of the witness skeleton at the frozen charge and equal shares. -/
private lemma condStat_tt {cp : stayGraph.CutPricing} (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    stayGraph.condStat cp.drawnRows cp.drawnRows_isProperLaw stayCharge true true
      = (3 * Real.sqrt 17 + 1) / 4 := by
  have hyt : stayDrawnExpectedCharge true = (3 * Real.sqrt 17 - 5) / 4 := if_pos rfl
  have hyf : stayDrawnExpectedCharge false = 1 := rfl
  rw [condStat_eq hc hm, if_pos ⟨rfl, rfl⟩, hyt, hyf]; ring

/-- **The cut solved charge at `T`** is `1`. Here the cut pricing is one of the witness skeleton at
the frozen charge and equal shares. -/
theorem drawn_solvedCharge_false (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    cp.solvedCharge false = 1 := by
  rw [solvedCharge_eq hc hm]; rfl

/-- **The cut solved charge at `A`** is `(1 + √17)/4`. Here the cut pricing is one of the witness
skeleton at the frozen charge and equal shares. -/
theorem drawn_solvedCharge_true (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    cp.solvedCharge true = (1 + Real.sqrt 17) / 4 := by
  rw [solvedCharge_eq hc hm]; exact if_pos rfl

/-- **The probability of the branching production** reads `0.3596`. Here the cut pricing is one of
the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_abs_output_sub_lt (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    |cp.output true true - 0.3596| < 1 / 10000 := by
  have hlb := sqrt17_lb
  have hub := sqrt17_ub
  rw [output_tt hc hm, abs_lt]; constructor <;> linarith

/-- **The solved charge through the branching production** reads `1.7808`. Here the cut pricing is
one of the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_abs_prodSolvedCharge_sub_lt (cp : stayGraph.CutPricing)
    (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    |cp.prodSolvedCharge true true - 1.7808| < 1 / 10000 := by
  have hlb := sqrt17_lb
  have hub := sqrt17_ub
  rw [prodSolvedCharge_tt hc hm, abs_lt]; constructor <;> linarith

/-- **The drawn mean accumulated charge from `A`** reads `1.8423`. Here the cut pricing is one of
the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_abs_statMean_sub_lt (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    |stayGraph.statMean cp.drawnRows cp.drawnRows_isProperLaw stayCharge true - 1.8423|
      < 1 / 10000 := by
  have hlb := sqrt17_lb
  have hub := sqrt17_ub
  rw [statMean_t hc hm, abs_lt]; constructor <;> linarith

/-- **The drawn mean is not the cut solved charge at `A`.** Here the cut pricing is one of the
witness skeleton at the frozen charge and equal shares. -/
theorem drawn_statMean_ne_solvedCharge (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    stayGraph.statMean cp.drawnRows cp.drawnRows_isProperLaw stayCharge true ≠
      cp.solvedCharge true := by
  have hlb := sqrt17_lb
  rw [statMean_t hc hm, drawn_solvedCharge_true cp hc hm]; intro h; linarith

/-- **The drawn conditional accumulated charge at the branching production** reads `3.3423`. Here
the cut pricing is one of the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_abs_condStat_sub_lt (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    |stayGraph.condStat cp.drawnRows cp.drawnRows_isProperLaw stayCharge true true - 3.3423|
      < 1 / 10000 := by
  have hlb := sqrt17_lb
  have hub := sqrt17_ub
  rw [condStat_tt hc hm, abs_lt]; constructor <;> linarith

/-- **The drawn conditional accumulated charge is not the cut solved charge through the production**
at the branching production. Here the cut pricing is one of the witness skeleton at the frozen
charge and equal shares. -/
theorem drawn_condStat_ne_prodSolvedCharge (cp : stayGraph.CutPricing)
    (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    stayGraph.condStat cp.drawnRows cp.drawnRows_isProperLaw stayCharge true true
      ≠ cp.prodSolvedCharge true true := by
  have hlb := sqrt17_lb
  rw [condStat_tt hc hm, prodSolvedCharge_tt hc hm]; intro h; linarith

/-- **The re-charted solved charge at `T`** is `1`. Here the cut pricing is one of the witness
skeleton at the frozen charge and equal shares. -/
theorem drawn_rechartChargedLfp_false (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    CutPricing.rechartChargedLfp (G := stayGraph) stayCharge cp false = 1 := by
  rw [rechartChargedLfp_eq hc hm]; rfl

/-- **The re-chart at the branching production of `A`** reads `1.3048`. Here the cut pricing is one
of the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_abs_rechart_true_true_sub_lt (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    |CutPricing.rechart (G := stayGraph) stayCharge cp true true - 1.3048| < 1 / 10000 := by
  have hlb := sqrt17_lb
  have hub := sqrt17_ub
  rw [rechart_eq hc hm, if_pos rfl, if_pos rfl, abs_lt]; constructor <;> linarith

/-- **The re-chart at the terminating production of `A`** reads `0.6952`. Here the cut pricing is
one of the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_abs_rechart_true_false_sub_lt (cp : stayGraph.CutPricing)
    (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    |CutPricing.rechart (G := stayGraph) stayCharge cp true false - 0.6952| < 1 / 10000 := by
  have hlb := sqrt17_lb
  have hub := sqrt17_ub
  rw [rechart_eq hc hm, if_pos rfl, if_neg (by simp), abs_lt]; constructor <;> linarith

/-- **The re-chart at `A` is not the equal shares**: its branching entry is not `1`. Here the cut
pricing is one of the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_rechart_true_true_ne_one (cp : stayGraph.CutPricing) (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    CutPricing.rechart (G := stayGraph) stayCharge cp true true ≠ 1 := by
  have hub := sqrt17_ub
  rw [rechart_eq hc hm, if_pos rfl, if_pos rfl]; intro h; linarith

/-- **The re-charted solved charge at `A`** reads `1.8423`, the drawn mean. Here the cut pricing is
one of the witness skeleton at the frozen charge and equal shares. -/
theorem drawn_abs_rechartChargedLfp_true_sub_lt (cp : stayGraph.CutPricing)
    (hc : cp.charge = stayCharge)
    (hm : cp.shares = (Condensation.cutGraph stayGraph).equalShares) :
    |CutPricing.rechartChargedLfp (G := stayGraph) stayCharge cp true - 1.8423|
      < 1 / 10000 := by
  have hlb := sqrt17_lb
  have hub := sqrt17_ub
  rw [rechartChargedLfp_eq hc hm, show stayDrawnExpectedCharge true =
    (3 * Real.sqrt 17 - 5) / 4 from if_pos rfl, abs_lt]; constructor <;> linarith

end CutDrawnStayWitness

end PricedGrammars
