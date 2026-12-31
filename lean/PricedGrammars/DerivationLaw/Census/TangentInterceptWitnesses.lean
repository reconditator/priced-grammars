/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.EntropyRate
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Concrete skeletons where the tangent intercept degenerates or its bounds fail

The bounds on the tangent intercept of the census pressure carry hypotheses. This file builds the
concrete skeletons that show three of them cannot be dropped, and computes everything about them
exactly: the pressure of every priced grammar carrying the prescribed rows, in closed form, and
the intercept it determines.

**The rigid one-rule component.** One rule, one production repeating it and one terminating it (a
cyclic component that is rigid: linear, with exactly one stay). Its census is one derivation per
size, so its pressure is the affine function `β·log π` of the order, where `π` is the repeating
production's row. An affine pressure has a vanishing tangent intercept, so along a sequence of
priced grammars whose repeating row tends to one the decay rate vanishes while the left intercept
and the discovery exponent stay at zero. A uniform positive lower bound on the left intercept is
therefore not decoration in the statement that vanishing decay rates push the discovery exponent to
one.

**Two repeating productions.** One rule repeating itself by either of two productions, carrying
`3/5` and `3/10`, and terminating by a third carrying `1/10`. Its pressure is
`log((3/5)^β + (3/10)^β)`, whose asymptotic slope is `log(3/5)`; the mass gap `𝒫(1) − b_∞` is
`log(3/2) ≈ 0.405` while the intercept at the order three is `2 log 3 − (8/3) log 2 ≈ 0.349`. So
the mass gap is not a lower bound for the intercept at large orders: the bound holds on the unit
interval and there only.

**A tie between a rigid and a non-rigid rule.** A start rule choosing between a rule that repeats
itself once and a rule that repeats itself by either of two productions (a linear cyclic component
with two stays, so not rigid). Its pressure is the greater of the two sides' pressures; the census
grows at rate `log 2`, strictly positive, yet with the rigid side strictly faster the pressure is
affine near the order one and its tangent intercept there vanishes. So a positive census growth rate
alone does not make the intercept at one strictly positive: a curvature hypothesis is needed.

## Main results

* `RigidSelfLoopWitness.pressure_eq`, `RigidSelfLoopWitness.leftTangentIntercept_eq_zero`,
  `RigidSelfLoopWitness.discoveryExponent_eq_zero`,
  `RigidSelfLoopWitness.rigid_selfLoop_intercept_witness` — the rigid one-rule component and its two
  degeneracies, assembled.
* `SlopeGapWitness.realPressure_eq`, `SlopeGapWitness.tendsto_logRateSum_div`,
  `SlopeGapWitness.tangentIntercept_three`, `SlopeGapWitness.slope_gap_witness` — the two-stay
  rule, its asymptotic slope and its intercept at the order three, assembled.
* `TiedBranchWitness.pressure_zero_eq`, `TiedBranchWitness.censusGrowth_eq`,
  `TiedBranchWitness.eventually_realPressure_eq`, `TiedBranchWitness.tangentIntercept_eq_zero`,
  `TiedBranchWitness.tied_branch_intercept_witness` — the tie and its vanishing intercept,
  assembled.
* `SlopeGapWitness.log_three_bounds` — the numerical bound the second witness needs, from the
  near-coincidence of `3^12` and `2^19`.

## Modeling decisions

* **Pricing coordinates.** Every sequence of grammars is built by realising a prescribed law at the
  unit charge through the chart; no probability row is edited and no law is reweighted.
* **Every priced grammar, not a chosen one.** The conclusions are proved for an arbitrary priced
  grammar carrying the prescribed rows — the charge and the shares stay free, and the rows of the
  start rule of the third witness are free too — and only the existence halves pick a law.
* **Closed forms, not estimates.** Each pressure is computed exactly from the stratum recursion,
  at every real order; nothing is approximated except the two decimal readings, which are stated
  as explicit numerical bounds.

## Scope

This module is a witness: three hand-built skeletons showing that the left-intercept bound of
`PricedGrammars.Skeleton.tendsto_discoveryExponent_atTop_one` cannot be dropped,
that the mass-gap bound of
`PricedGrammars.Skeleton.exists_asymptSlope_le_tangentIntercept` fails beyond the
unit interval, and that a positive census growth rate does not replace the curvature hypothesis of
`PricedGrammars.Skeleton.tangentIntercept_one_pos_of_curvature`; nothing here is a
result about every admissible grammar.

1. **Three skeletons.** Nothing here classifies the skeletons with a degenerate intercept; these
   are three of them, exhibited.
2. **The sequences are not canonical.** The existence halves exhibit one sequence of laws each; no
   claim is made that they are the only ones, or extremal in any sense.
3. **No converse.** That these configurations are the only obstructions is neither claimed nor
   proved.
4. **The numerical readings are bounds.** The two decimal values are stated as strict bounds, within
   one thousandth of each, not as exact values.

## Tags

skeleton, witness, rigid component, pressure, tangent intercept, discovery exponent, decay rate,
asymptotic slope, tie
-/

@[expose] public section

open Filter

open scoped Topology ENNReal

namespace PricedGrammars

namespace RigidSelfLoopWitness

/-! ### The rigid one-rule component -/

/-- **The rigid one-rule component**: one rule with two productions, one repeating the rule once and
one terminating, neither carrying a traversal surcharge. -/
abbrev skeleton : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rule of the rigid one-rule component has two productions. -/
theorem skeleton_n (R : Unit) : skeleton.n R = 2 := rfl

/-- Every rule of the rigid one-rule component derives a finite tree. -/
theorem skeleton_productive : skeleton.Productive := fun R =>
  Skeleton.IsProductive.step (G := skeleton) (R := R) false fun _ h => absurd rfl h

/-- The repeating production of the rigid one-rule component carries one reference to the rule. -/
theorem mult_true (T : Unit) :
    skeleton.mult () (true : skeleton.Production ()) T = if T = () then 1 else 0 := by
  simp

/-- The terminating production of the rigid one-rule component carries no reference. -/
theorem mult_false (T : Unit) : skeleton.mult () (false : skeleton.Production ()) T = 0 := rfl

/-- A repeating production of the rigid one-rule component carries one reference to the rule. -/
theorem stay_mem {p : skeleton.Production ()} (hp : p ∈ ({true} : Finset (skeleton.Production ())))
    (T : Unit) :
    skeleton.mult () p T = if T = () then 1 else 0 := by
  rw [Finset.mem_singleton] at hp
  rw [hp]
  exact mult_true T

/-- The terminating productions of the rigid one-rule component. -/
theorem exit_mem {p : skeleton.Production ()} (hp : p ∈ ({false} : Finset (skeleton.Production ())))
    (T : Unit) : skeleton.mult () p T = 0 := by
  rw [Finset.mem_singleton] at hp
  rw [hp]
  exact mult_false T

/-- The two productions of the rigid one-rule component are the repeating one and the terminating
one. -/
theorem cover (p : skeleton.Production ()) :
    p ∈ ({true} : Finset (skeleton.Production ())) ∨ p ∈ ({false} : Finset (skeleton.Production ()))
        := by
  cases p with
  | false => exact Or.inr (Finset.mem_singleton_self _)
  | true => exact Or.inl (Finset.mem_singleton_self _)

/-! ### The pressure of a priced grammar on the rigid one-rule component -/

/-- The rows of a priced grammar on the rigid one-rule component are strictly positive. -/
theorem output_pos (P : skeleton.PricedGrammar) (p : skeleton.Production ()) : 0 < P.output () p :=
  P.output_pos () p

/-- **The pressure of a priced grammar on the rigid one-rule component is affine in the order**: the
census is one derivation per size, of likelihood the repeating row to the size less one times the
terminating row. -/
theorem pressure_eq (P : skeleton.PricedGrammar) (β : ℝ) :
    P.pressure () β = ((β * Real.log (P.output () true) : ℝ) : EReal) := by
  have hQ : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have hct : (∑ p ∈ ({true} : Finset (skeleton.Production ())),
      ENNReal.ofReal (P.output () p) ^ β) = ENNReal.ofReal (P.output () true ^ β) := by
    rw [Finset.sum_singleton, ENNReal.ofReal_rpow_of_pos (output_pos P true)]
  have hdt : (∑ p ∈ ({false} : Finset (skeleton.Production ())),
      ENNReal.ofReal (P.output () p) ^ β) = ENNReal.ofReal (P.output () false ^ β) := by
    rw [Finset.sum_singleton, ENNReal.ofReal_rpow_of_pos (output_pos P false)]
  rw [P.pressure_eq (), SelfLoopCensus.pressure_eq_log P.output
        (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β
    ({true} : Finset (skeleton.Production ())) ({false} : Finset (skeleton.Production ()))
    (fun p hp => stay_mem hp) (fun p hp => exit_mem hp) cover
    (by rw [hct]; exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos (output_pos P true) β))
    (by rw [hct]; exact ENNReal.ofReal_ne_top)
    (by rw [hdt]; exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos (output_pos P false) β))
    (by rw [hdt]; exact ENNReal.ofReal_ne_top), hct,
    ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos (output_pos P true) β),
    Real.log_rpow (output_pos P true)]

/-- **The real pressure of a priced grammar on the rigid one-rule component is affine in the
order.** -/
theorem realPressure_eq (P : skeleton.PricedGrammar) (β : ℝ) :
    P.realPressure () β = β * Real.log (P.output () true) := by
  rw [P.realPressure_eq (), Skeleton.realPressure_apply, ← P.pressure_eq (),
    pressure_eq P β]
  exact EReal.toReal_coe _

/-! ### The two degeneracies -/

/-- **The left intercept of a priced grammar on the rigid one-rule component vanishes**: an affine
pressure meets the value at order zero along its own tangent. -/
theorem leftTangentIntercept_eq_zero (P : skeleton.PricedGrammar) :
    P.leftTangentIntercept () = 0 := by
  have hbase : HasDerivAt (fun y : ℝ => y * Real.log (P.output () true))
      (Real.log (P.output () true)) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (Real.log (P.output () true))
  have hderiv : HasDerivWithinAt (P.realPressure ()) (Real.log (P.output () true))
      (Set.Iio 1) 1 := by
    refine HasDerivWithinAt.congr_of_eventuallyEq hbase.hasDerivWithinAt ?_
      (realPressure_eq P 1)
    filter_upwards with x
    exact realPressure_eq P x
  have hleft : ConvexPressure.leftDeriv (P.realPressure ()) 1
      = Real.log (P.output () true) := hderiv.derivWithin (uniqueDiffWithinAt_Iio 1)
  rw [P.leftTangentIntercept_eq (), Skeleton.leftTangentIntercept_eq,
    ConvexPressure.gapLeft, ← P.realPressure_eq (), hleft, realPressure_eq P 1]
  ring

/-- **The discovery exponent of a priced grammar on the rigid one-rule component vanishes**: its
census does not grow exponentially. -/
theorem discoveryExponent_eq_zero (P : skeleton.PricedGrammar) :
    P.discoveryExponent () = 0 := by
  have hQ : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have hb : skeleton.censusGrowth P.output () ≤ 0 := by
    rw [skeleton.censusGrowth_eq P.output (), ← P.pressure_eq (), pressure_eq P 0]
    simp
  rw [P.discoveryExponent_eq ()]
  exact Skeleton.discoveryExponent_eq_zero_of_censusGrowth_nonpos hQ hb

/-- **The decay rate of a priced grammar on the rigid one-rule component is minus the logarithm of
its repeating row.** -/
theorem sizeDecayRate_eq (P : skeleton.PricedGrammar) :
    P.sizeDecayRate () = ((-Real.log (P.output () true) : ℝ) : EReal) := by
  rw [P.sizeDecayRate_eq (), skeleton.sizeDecayRate_eq P.output (), ← P.pressure_eq (),
    pressure_eq P 1, ← EReal.coe_neg, one_mul]

/-! ### A sequence of priced grammars whose repeating row tends to one -/

/-- The law of the rigid one-rule component that repeats with probability `1 − 1/(k+2)`. -/
noncomputable def rows (k : ℕ) : skeleton.ProdFun :=
  fun _ p => cond p (1 - 1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 2))

/-- The repeating row of the `k`-th law of the rigid one-rule component. -/
theorem rows_true (k : ℕ) : rows k () true = 1 - 1 / ((k : ℝ) + 2) := rfl

/-- The `k`-th law of the rigid one-rule component is strictly positive. -/
theorem rows_pos (k : ℕ) : skeleton.IsPositiveLaw (rows k) := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  intro R p
  cases p with
  | false =>
      rw [show rows k R false = 1 / ((k : ℝ) + 2) from rfl]
      positivity
  | true =>
      rw [show rows k R true = 1 - 1 / ((k : ℝ) + 2) from rfl]
      have h2 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one hk]
        linarith
      linarith

/-- The `k`-th law of the rigid one-rule component is proper and subcritical. -/
theorem rows_law (k : ℕ) : skeleton.IsProperLaw (rows k) ∧ skeleton.IsSubcriticalLaw (rows k) := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hpos := rows_pos k
  refine ⟨⟨fun R p => le_of_lt (hpos R p), fun R => ?_⟩, ?_⟩
  · rw [Fintype.sum_bool, show rows k R true = 1 - 1 / ((k : ℝ) + 2) from rfl,
      show rows k R false = 1 / ((k : ℝ) + 2) from rfl]
    ring
  · refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt
      (fun R p => le_of_lt (hpos R p)) (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
    have hentry : (skeleton.meanMatrix (rows k)).mulVec (fun _ => 1) R
        = 1 - 1 / ((k : ℝ) + 2) := by
      rw [Matrix.mulVec]
      simp only [dotProduct, Skeleton.meanMatrix_apply, Finset.univ_unique,
        Finset.sum_singleton, mul_one]
      rw [Fintype.sum_bool, show rows k R true = 1 - 1 / ((k : ℝ) + 2) from rfl,
        show rows k R false = 1 / ((k : ℝ) + 2) from rfl,
        show ((skeleton.mult R true () : ℕ) : ℝ) = 1 by norm_num,
        show ((skeleton.mult R false () : ℕ) : ℝ) = 0 by norm_num]
      ring
    rw [hentry]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith

/-- **Priced grammars on the rigid one-rule component whose repeating row tends to one exist.** -/
theorem exists_seq_tendsto_one : ∃ P : ℕ → skeleton.PricedGrammar,
    Tendsto (fun k => (P k).output () true) atTop (𝓝 1) := by
  have hchoice : ∀ k : ℕ, ∃ P : skeleton.PricedGrammar,
      P.charge = (fun _ _ => 1) ∧ P.output = rows k := by
    intro k
    obtain ⟨hQp, hsub⟩ := rows_law k
    exact Skeleton.exists_pricedGrammar_charge_output skeleton_productive
      (fun _ _ => one_pos) hQp (rows_pos k) hsub
  choose P hcharge hout using hchoice
  refine ⟨P, ?_⟩
  have heq : ∀ k, (P k).output () true = 1 - 1 / ((k : ℝ) + 2) := by
    intro k
    rw [hout k, rows_true]
  refine Tendsto.congr (fun k => (heq k).symm) ?_
  have hten : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub hten

/-! ### The witness, assembled -/

/-- **The uniform lower bound on the left intercept cannot be dropped.** On the rigid one-rule
component there are priced grammars whose repeating row tends to one; along any such sequence the
decay rate vanishes, while the left intercept and the discovery exponent are zero at every index. -/
theorem rigid_selfLoop_intercept_witness :
    (∃ P : ℕ → skeleton.PricedGrammar,
      Tendsto (fun k => (P k).output () true) atTop (𝓝 1)) ∧
    ∀ P : ℕ → skeleton.PricedGrammar,
      Tendsto (fun k => (P k).output () true) atTop (𝓝 1) →
      Tendsto (fun k => (P k).sizeDecayRate ()) atTop (𝓝 0) ∧
      (∀ k, (P k).leftTangentIntercept () = 0) ∧ ∀ k, (P k).discoveryExponent () = 0 := by
  refine ⟨exists_seq_tendsto_one, fun P hP => ⟨?_, fun k => leftTangentIntercept_eq_zero (P k),
    fun k => discoveryExponent_eq_zero (P k)⟩⟩
  have hlog : Tendsto (fun k => -Real.log ((P k).output () true)) atTop (𝓝 0) := by
    have hcont : Tendsto (fun k => Real.log ((P k).output () true)) atTop (𝓝 0) := by
      have h : Tendsto (fun k => Real.log ((P k).output () true)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hP
      rwa [Real.log_one] at h
    simpa using hcont.neg
  have hcoe : Tendsto (fun k => (((-Real.log ((P k).output () true) : ℝ)) : EReal)) atTop
      (𝓝 ((0 : ℝ) : EReal)) := EReal.tendsto_coe.2 hlog
  rw [EReal.coe_zero] at hcoe
  exact hcoe.congr fun k => (sizeDecayRate_eq (P k)).symm

end RigidSelfLoopWitness

namespace SlopeGapWitness

open InformationTheory.EntropyRate ProbabilityTheory.QuasiPower

/-! ### One rule with two repeating productions -/

/-- **The two-stay rule**: one rule with two productions repeating it and one terminating it, none
carrying a traversal surcharge. -/
abbrev skeleton : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p.val ≤ 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The two-stay rule has three productions. -/
theorem skeleton_n (R : Unit) : skeleton.n R = 3 := rfl

/-- The two-stay rule derives a finite tree. -/
theorem skeleton_productive : skeleton.Productive := fun R =>
  Skeleton.IsProductive.step (G := skeleton) (R := R) 2 fun _ h => absurd rfl h

/-- The two repeating productions of the two-stay rule carry one reference to the rule. -/
theorem stay_mem {p : skeleton.Production ()} (hp : p ∈ ({0, 1} : Finset (skeleton.Production ())))
    (T : Unit) : skeleton.mult () p T = if T = () then 1 else 0 := by
  have hval : p.val ≤ 1 := by
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; norm_num
    · rw [Finset.mem_singleton.1 h]; norm_num
  simp [hval]

/-- The terminating production of the two-stay rule carries no reference. -/
theorem exit_mem {p : skeleton.Production ()} (hp : p ∈ ({2} : Finset (skeleton.Production ())))
    (T : Unit) : skeleton.mult () p T = 0 := by
  rw [Finset.mem_singleton.1 hp]
  rfl

/-- The three productions of the two-stay rule split into the two repeating ones and the terminating
one. -/
theorem cover (p : skeleton.Production ()) :
    p ∈ ({0, 1} : Finset (skeleton.Production ())) ∨ p ∈ ({2} : Finset (skeleton.Production ()))
        := by
  fin_cases p
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

/-! ### The prescribed rows -/

/-- The prescribed rows of the two-stay rule: the two repeating productions carry `3/5` and `3/10`,
the terminating one `1/10`. -/
noncomputable def rows : skeleton.ProdFun :=
  fun _ p => if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10

/-- The prescribed rows of the two-stay rule are strictly positive. -/
theorem rows_pos : skeleton.IsPositiveLaw rows := by
  intro R p
  rw [rows]
  by_cases h0 : p.val = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    by_cases h1 : p.val = 1
    · rw [if_pos h1]; norm_num
    · rw [if_neg h1]; norm_num

/-- The prescribed rows of the two-stay rule are a proper law and are subcritical. -/
theorem rows_law : skeleton.IsProperLaw rows ∧ skeleton.IsSubcriticalLaw rows := by
  have hsum : ∀ R : Unit, ∑ p : skeleton.Production (), rows R p = 1 := by
    intro R
    rw [Fin.sum_univ_three]
    norm_num [rows]
  refine ⟨⟨fun R p => le_of_lt (rows_pos R p), hsum⟩, ?_⟩
  refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt
    (fun R p => le_of_lt (rows_pos R p)) (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
  have hentry : (skeleton.meanMatrix rows).mulVec (fun _ => 1) R = 9 / 10 := by
    rw [Matrix.mulVec]
    simp only [dotProduct, Skeleton.meanMatrix_apply, Finset.univ_unique,
      Finset.sum_singleton, mul_one]
    rw [Fin.sum_univ_three]
    norm_num [rows, skeleton]
  rw [hentry]
  norm_num

/-! ### The pressure of a priced grammar carrying the prescribed rows -/

/-- The rate family `3/5`, `3/10` of the two repeating productions of the two-stay rule. -/
noncomputable def rates : Fin 2 → ℝ := ![3 / 5, 3 / 10]

/-- The rates of the two-stay rule are strictly positive. -/
theorem rates_pos (j : Fin 2) : 0 < rates j := by
  fin_cases j <;> norm_num [rates]

/-- The rate sum of the two-stay rule is the sum of the two powers. -/
theorem gradedSum_rates (β : ℝ) :
    gradedSum rates β = (3 / 5 : ℝ) ^ β + (3 / 10 : ℝ) ^ β := by
  rw [gradedSum, Fin.sum_univ_two]
  rfl

/-- **The real pressure of a priced grammar on the two-stay rule carrying the prescribed rows** is
the logarithm of the sum of the two repeating rows, each raised to the order. -/
theorem realPressure_eq (P : skeleton.PricedGrammar)
    (hrow : ∀ p : skeleton.Production (), P.output () p =
      if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10)
    (β : ℝ) : P.realPressure () β = logRateSum rates β := by
  have hQ : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have h0 : P.output () 0 = 3 / 5 := by rw [hrow]; norm_num
  have h1 : P.output () 1 = 3 / 10 := by rw [hrow]; norm_num
  have h2 : P.output () 2 = 1 / 10 := by rw [hrow]; norm_num
  have hct : (∑ p ∈ ({0, 1} : Finset (skeleton.Production ())),
      ENNReal.ofReal (P.output () p) ^ β)
      = ENNReal.ofReal ((3 / 5 : ℝ) ^ β + (3 / 10 : ℝ) ^ β) := by
    rw [Finset.sum_pair (by decide : (0 : skeleton.Production ()) ≠ 1), h0, h1,
      ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
      ← ENNReal.ofReal_add (Real.rpow_nonneg (by norm_num) β) (Real.rpow_nonneg (by norm_num) β)]
  have hdt : (∑ p ∈ ({2} : Finset (skeleton.Production ())), ENNReal.ofReal (P.output () p) ^ β)
      = ENNReal.ofReal ((1 / 10 : ℝ) ^ β) := by
    rw [Finset.sum_singleton, h2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hpos : (0 : ℝ) < (3 / 5 : ℝ) ^ β + (3 / 10 : ℝ) ^ β := by
    have ha := Real.rpow_pos_of_pos (show (0:ℝ) < 3/5 by norm_num) β
    have hb := Real.rpow_pos_of_pos (show (0:ℝ) < 3/10 by norm_num) β
    linarith
  rw [P.realPressure_eq (), Skeleton.realPressure_apply, ← P.pressure_eq (),
    P.pressure_eq (), SelfLoopCensus.pressure_eq_log P.output
        (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β
      ({0, 1} : Finset (skeleton.Production ())) ({2} : Finset (skeleton.Production ()))
      (fun p hp => stay_mem hp) (fun p hp => exit_mem hp) cover
      (by rw [hct]; exact ENNReal.ofReal_ne_zero_iff.2 hpos)
      (by rw [hct]; exact ENNReal.ofReal_ne_top)
      (by rw [hdt]
          exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos (by norm_num) β))
      (by rw [hdt]; exact ENNReal.ofReal_ne_top), hct,
    ENNReal.log_ofReal_of_pos hpos, EReal.toReal_coe, logRateSum, gradedSum_rates]

/-! ### The asymptotic slope and the mass gap -/

/-- The rate sum of the two-stay rule splits off its dominant term. -/
theorem gradedSum_rates_eq (β : ℝ) :
    gradedSum rates β = (3 / 5 : ℝ) ^ β * (1 + (1 / 2 : ℝ) ^ β) := by
  rw [gradedSum_rates, mul_add, mul_one, ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

/-- The logarithm of the rate sum of the two-stay rule is the dominant line plus a vanishing
correction. -/
theorem logRateSum_rates_eq (β : ℝ) :
    logRateSum rates β = β * Real.log (3 / 5) + Real.log (1 + (1 / 2 : ℝ) ^ β) := by
  have hb : (0 : ℝ) < (1 / 2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
  rw [logRateSum, gradedSum_rates_eq,
    Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) β)) (by linarith),
    Real.log_rpow (by norm_num)]

/-- **The pressure per unit order of the two-stay rule converges to the logarithm of the dominant
row.** -/
theorem tendsto_logRateSum_div :
    Filter.Tendsto (fun β => logRateSum rates β / β) Filter.atTop (𝓝 (Real.log (3 / 5))) := by
  have hzero : Filter.Tendsto (fun β : ℝ => (1 / 2 : ℝ) ^ β) Filter.atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num)
  have hlog : Filter.Tendsto (fun β : ℝ => Real.log (1 + (1 / 2 : ℝ) ^ β)) Filter.atTop (𝓝 0) := by
    have hcont : Filter.Tendsto (fun β : ℝ => Real.log (1 + (1 / 2 : ℝ) ^ β)) Filter.atTop
        (𝓝 (Real.log (1 + 0))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add hzero)
    simpa using hcont
  have hdiv : Filter.Tendsto (fun β : ℝ => Real.log (1 + (1 / 2 : ℝ) ^ β) / β) Filter.atTop
      (𝓝 0) := hlog.div_atTop Filter.tendsto_id
  have hsum := (tendsto_const_nhds (x := Real.log (3 / 5)) (f := Filter.atTop)).add hdiv
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [logRateSum_rates_eq, add_div, mul_comm, mul_div_assoc, div_self (ne_of_gt hβ), mul_one]

/-! ### The numerical values -/

/-- A two-sided bound on the logarithm of three, from the near-coincidence of `3^12` and
`2^19`. -/
theorem log_three_bounds : 1.098604 < Real.log 3 ∧ Real.log 3 < 1.098621 := by
  have hX : (12 : ℝ) * Real.log 3 - 19 * Real.log 2 = Real.log (531441 / 524288) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (531441 : ℝ) = 3 ^ (12 : ℕ) by norm_num,
      show (524288 : ℝ) = 2 ^ (19 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hub : Real.log (531441 / 524288 : ℝ) ≤ 531441 / 524288 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hlb : 1 - 524288 / 531441 ≤ Real.log (531441 / 524288 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 524288 / 531441 by norm_num)
    rw [show (524288 : ℝ) / 531441 = (531441 / 524288 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have h2u := Real.log_two_lt_d9
  have h2l := Real.log_two_gt_d9
  constructor
  · linarith
  · linarith

/-- The mass gap of a priced grammar on the two-stay rule carrying the prescribed rows is the
logarithm of `3/2`. -/
theorem massGap_eq (P : skeleton.PricedGrammar)
    (hrow : ∀ p : skeleton.Production (), P.output () p =
      if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10) :
    P.realPressure () 1 - Real.log (3 / 5) = Real.log 3 - Real.log 2 := by
  rw [realPressure_eq P hrow 1, logRateSum, gradedSum_rates]
  rw [show (3 / 5 : ℝ) ^ (1 : ℝ) + (3 / 10 : ℝ) ^ (1 : ℝ) = 9 / 10 by
    rw [Real.rpow_one, Real.rpow_one]; norm_num]
  rw [show (9 / 10 : ℝ) = 3 / 5 * (3 / 2) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-! ### The tangent intercept at the order three -/

/-- The rate sum of the two-stay rule at the order three. -/
theorem gradedSum_rates_three : gradedSum rates (3 : ℝ) = 243 / 1000 := by
  have h1 : ((3 : ℝ) / 5) ^ (3 : ℝ) = 27 / 125 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2 : ((3 : ℝ) / 10) ^ (3 : ℝ) = 27 / 1000 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [gradedSum_rates, h1, h2]
  norm_num

/-- The weighted logarithm sum of the rates of the two-stay rule at the order three. -/
theorem sum_rates_three :
    (∑ j, rates j ^ (3 : ℝ) * Real.log (rates j))
      = 27 / 125 * Real.log (3 / 5) + 27 / 1000 * Real.log (3 / 10) := by
  have h1 : ((3 : ℝ) / 5) ^ (3 : ℝ) = 27 / 125 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2 : ((3 : ℝ) / 10) ^ (3 : ℝ) = 27 / 1000 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [Fin.sum_univ_two]
  have e0 : rates 0 = 3 / 5 := rfl
  have e1 : rates 1 = 3 / 10 := rfl
  rw [e0, e1, h1, h2]

/-- **The tangent intercept at the order three**, in closed form, for a priced grammar on the
two-stay rule carrying the prescribed rows. -/
theorem tangentIntercept_three (P : skeleton.PricedGrammar)
    (hrow : ∀ p : skeleton.Production (), P.output () p =
      if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10) :
    P.tangentIntercept () 3 = 2 * Real.log 3 - 8 / 3 * Real.log 2 := by
  have hderiv : HasDerivAt (P.realPressure ())
      ((∑ j, rates j ^ (3 : ℝ) * Real.log (rates j)) / gradedSum rates 3) 3 := by
    refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_logRateSum rates_pos 3) ?_
    filter_upwards with x
    exact realPressure_eq P hrow x
  have hP3 : P.realPressure () 3 = Real.log (243 / 1000) := by
    rw [realPressure_eq P hrow 3, logRateSum, gradedSum_rates_three]
  have l10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have l35 : Real.log (3 / 5 : ℝ) = Real.log 3 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have l310 : Real.log (3 / 10 : ℝ) = Real.log 3 - Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), l10]
    ring
  have l243 : Real.log (243 / 1000 : ℝ) = 5 * Real.log 3 - 3 * Real.log 2 - 3 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (243 : ℝ) = 3 ^ (5 : ℕ) by norm_num, show (1000 : ℝ) = 10 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow, l10]
    push_cast
    ring
  rw [P.tangentIntercept_eq (), Skeleton.tangentIntercept_eq, ← P.realPressure_eq (),
    ConvexPressure.gap_eq_of_hasDerivAt hderiv, hP3, gradedSum_rates_three, sum_rates_three,
    l35, l310, l243]
  ring

/-! ### The witness, assembled -/

/-- **The mass-gap bound on the tangent intercept fails at large orders.** On the two-stay rule,
with two repeating productions carrying `3/5` and `3/10` and one terminating production carrying
`1/10`, the mass gap is about `0.405` while the intercept at the order three is about `0.349`. -/
theorem slope_gap_witness :
    (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
        ∀ p : Fin 3, P.output () p =
          if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10) ∧
    ∀ P : skeleton.PricedGrammar,
      (∀ p : Fin 3, P.output () p =
        if p.val = 0 then 3 / 5 else if p.val = 1 then 3 / 10 else 1 / 10) →
      ∃ bInf : ℝ, Tendsto (fun β : ℝ => P.realPressure () β / β) atTop (𝓝 bInf) ∧
        |P.realPressure () 1 - bInf - 0.405| < 1 / 1000 ∧
        |P.tangentIntercept () 3 - 0.349| < 1 / 1000 ∧
        P.tangentIntercept () 3 < P.realPressure () 1 - bInf := by
  obtain ⟨hlow, hupp⟩ := log_three_bounds
  have h2u := Real.log_two_lt_d9
  have h2l := Real.log_two_gt_d9
  constructor
  · intro γ hγ
    obtain ⟨hQp, hsub⟩ := rows_law
    obtain ⟨P, hcharge, hout⟩ := Skeleton.exists_pricedGrammar_charge_output
      skeleton_productive hγ hQp rows_pos hsub
    refine ⟨P, hcharge, fun p => ?_⟩
    rw [hout]
    rfl
  · intro P hrow
    refine ⟨Real.log (3 / 5), ?_, ?_, ?_, ?_⟩
    · refine tendsto_logRateSum_div.congr' ?_
      filter_upwards with β
      rw [realPressure_eq P hrow β]
    · rw [massGap_eq P hrow, abs_lt]
      constructor <;> norm_num <;> linarith
    · rw [tangentIntercept_three P hrow, abs_lt]
      constructor <;> norm_num <;> linarith
    · rw [tangentIntercept_three P hrow, massGap_eq P hrow]
      linarith

end SlopeGapWitness

namespace TiedBranchWitness

/-! ### A start rule choosing between a rigid rule and a non-rigid one -/

/-- **The three-rule skeleton**: the start chooses between the second and the third; the second
repeats itself once or stops; the third repeats itself by either of two productions or stops by
either of three. -/
abbrev skeleton : Skeleton (Fin 3) where
  Production R := Fin (![2, 2, 5] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨ (R = 1 ∧ p.val = 0 ∧ S = 1) ∨
      (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production of the start rule of the three-rule skeleton that reaches the repeating rule. -/
def toOne : skeleton.Production 0 := ⟨0, by norm_num⟩

/-- The production of the start rule of the three-rule skeleton that reaches the non-rigid rule. -/
def toTwo : skeleton.Production 0 := ⟨1, by norm_num⟩

/-- The repeating production of the second rule of the three-rule skeleton. -/
def stayOne : skeleton.Production 1 := ⟨0, by norm_num⟩

/-- The terminating production of the second rule of the three-rule skeleton. -/
def exitOne : skeleton.Production 1 := ⟨1, by norm_num⟩

/-- The first repeating production of the third rule of the three-rule skeleton. -/
def stayTwoA : skeleton.Production 2 := ⟨0, by simp⟩

/-- The second repeating production of the third rule of the three-rule skeleton. -/
def stayTwoB : skeleton.Production 2 := ⟨1, by simp⟩

/-- The first terminating production of the third rule of the three-rule skeleton. -/
def exitTwoA : skeleton.Production 2 := ⟨2, by simp⟩

/-- The second terminating production of the third rule of the three-rule skeleton. -/
def exitTwoB : skeleton.Production 2 := ⟨3, by simp⟩

/-- The third terminating production of the third rule of the three-rule skeleton. -/
def exitTwoC : skeleton.Production 2 := ⟨4, by simp⟩

/-- The second rule of the three-rule skeleton derives a finite tree. -/
theorem productive_one : skeleton.IsProductive 1 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 1) exitOne fun _ h => absurd rfl h

/-- The third rule of the three-rule skeleton derives a finite tree. -/
theorem productive_two : skeleton.IsProductive 2 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 2) exitTwoA fun _ h => absurd rfl h

/-- Every rule of the three-rule skeleton derives a finite tree. -/
theorem skeleton_productive : skeleton.Productive := by
  intro R
  fin_cases R
  · refine Skeleton.IsProductive.step (G := skeleton) (R := 0) toOne fun S h => ?_
    have hS : S = 1 := by
      by_contra hne
      exact h (by simp [toOne, hne])
    rw [hS]
    exact productive_one
  · exact productive_one
  · exact productive_two

/-! ### What each production references -/

/-- The start rule's first production in the three-rule skeleton references the second rule once. -/
theorem mult_toOne (T : Fin 3) : skeleton.mult 0 toOne T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [toOne, h]

/-- The start rule's second production in the three-rule skeleton references the third rule once. -/
theorem mult_toTwo (T : Fin 3) : skeleton.mult 0 toTwo T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [toTwo, h]

/-- In the three-rule skeleton the second rule's repeating production references it once. -/
theorem mult_stayOne (T : Fin 3) : skeleton.mult 1 stayOne T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [stayOne, h]

/-- The second rule's terminating production in the three-rule skeleton references nothing. -/
theorem mult_exitOne (T : Fin 3) : skeleton.mult 1 exitOne T = 0 := by
  simp [exitOne]

/-- In the three-rule skeleton the third rule's first repeating production references it once. -/
theorem mult_stayTwoA (T : Fin 3) : skeleton.mult 2 stayTwoA T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [stayTwoA, h]

/-- In the three-rule skeleton the third rule's second repeating production references it once. -/
theorem mult_stayTwoB (T : Fin 3) : skeleton.mult 2 stayTwoB T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [stayTwoB, h]

/-- The third rule's first terminating production in the three-rule skeleton references nothing. -/
theorem mult_exitTwoA (T : Fin 3) : skeleton.mult 2 exitTwoA T = 0 := by
  simp [exitTwoA]

/-- The third rule's second terminating production in the three-rule skeleton references nothing. -/
theorem mult_exitTwoB (T : Fin 3) : skeleton.mult 2 exitTwoB T = 0 := by
  simp [exitTwoB]

/-- The third rule's third terminating production in the three-rule skeleton references nothing. -/
theorem mult_exitTwoC (T : Fin 3) : skeleton.mult 2 exitTwoC T = 0 := by
  simp [exitTwoC]

/-! ### The two sides of each rule -/

/-- The second rule's productions in the three-rule skeleton are its repeating one and its
terminating one. -/
theorem cover_one (p : skeleton.Production 1) :
    p ∈ ({stayOne} : Finset (skeleton.Production 1)) ∨ p ∈ ({exitOne} : Finset (skeleton.Production
        1)) := by
  have h : p.val < 2 := p.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1) with h0 | h0
  · exact Or.inl (Finset.mem_singleton.2 (Fin.ext h0))
  · exact Or.inr (Finset.mem_singleton.2 (Fin.ext h0))

/-- The third rule's productions in the three-rule skeleton are its two repeating ones and its three
terminating ones. -/
theorem cover_two (p : skeleton.Production 2) :
    p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)) ∨
      p ∈ ({exitTwoA, exitTwoB, exitTwoC} : Finset (skeleton.Production 2)) := by
  have h : p.val < 5 := p.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4) with
    h0 | h0 | h0 | h0 | h0
  · refine Or.inl ?_
    rw [Fin.ext h0 (b := stayTwoA)]
    exact Finset.mem_insert_self _ _
  · refine Or.inl ?_
    rw [Fin.ext h0 (b := stayTwoB)]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine Or.inr ?_
    rw [Fin.ext h0 (b := exitTwoA)]
    exact Finset.mem_insert_self _ _
  · refine Or.inr ?_
    rw [Fin.ext h0 (b := exitTwoB)]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · refine Or.inr ?_
    rw [Fin.ext h0 (b := exitTwoC)]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-! ### The census of each rule at the prescribed rows -/

section Rows

variable {θA θB : ℝ} (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3)

include hA in
/-- The repeating row of the second rule of the three-rule skeleton is `θ_A`. Here the priced
grammar carries at the second rule the prescribed rows, of repeating probability `θ_A`. -/
theorem output_stayOne : P.output 1 stayOne = θA := by
  rw [hA]
  norm_num [stayOne]

include hA in
/-- The terminating row of the second rule of the three-rule skeleton is `1 − θ_A`. Here the priced
grammar carries at the second rule the prescribed rows, of repeating probability `θ_A`. -/
theorem output_exitOne : P.output 1 exitOne = 1 - θA := by
  rw [hA]
  norm_num [exitOne]

include hB in
/-- The first repeating row of the third rule of the three-rule skeleton is `θ_B/2`. Here the priced
grammar carries at the third rule the prescribed rows, of probability `θ_B/2` on each repeating
production. -/
theorem output_stayTwoA : P.output 2 stayTwoA = θB / 2 := by
  rw [hB]
  norm_num [stayTwoA]

include hB in
/-- The second repeating row of the third rule of the three-rule skeleton is `θ_B/2`. Here the
priced grammar carries at the third rule the prescribed rows, of probability `θ_B/2` on each
repeating production. -/
theorem output_stayTwoB : P.output 2 stayTwoB = θB / 2 := by
  rw [hB]
  norm_num [stayTwoB]

include hB in
/-- The first terminating row of the third rule of the three-rule skeleton is `(1 − θ_B)/3`. Here
the priced grammar carries at the third rule the prescribed rows, of probability `θ_B/2` on each
repeating production. -/
theorem output_exitTwoA : P.output 2 exitTwoA = (1 - θB) / 3 := by
  rw [hB]
  norm_num [exitTwoA]

include hB in
/-- The second terminating row of the third rule of the three-rule skeleton is `(1 − θ_B)/3`. Here
the priced grammar carries at the third rule the prescribed rows, of probability `θ_B/2` on each
repeating production. -/
theorem output_exitTwoB : P.output 2 exitTwoB = (1 - θB) / 3 := by
  rw [hB]
  norm_num [exitTwoB]

include hB in
/-- The third terminating row of the third rule of the three-rule skeleton is `(1 − θ_B)/3`. Here
the priced grammar carries at the third rule the prescribed rows, of probability `θ_B/2` on each
repeating production. -/
theorem output_exitTwoC : P.output 2 exitTwoC = (1 - θB) / 3 := by
  rw [hB]
  norm_num [exitTwoC]

include hA in
/-- **The stratum sums of the second rule of the three-rule skeleton**, at every order: a run of
repetitions and one stop. Here the priced grammar carries at the second rule the prescribed rows, of
repeating probability `θ_A`. -/
theorem strataSum_one_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 1 (n + 1) β
      = (ENNReal.ofReal θA ^ β) ^ n * ENNReal.ofReal (1 - θA) ^ β := by
  have hQ : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  rw [SelfLoopCensus.strataSum_eq P.output (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β
    ({stayOne} : Finset (skeleton.Production 1)) ({exitOne} : Finset (skeleton.Production 1))
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact mult_stayOne)
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact mult_exitOne) cover_one n,
    Finset.sum_singleton, Finset.sum_singleton, output_stayOne P hA, output_exitOne P hA]

include hB in
/-- **The stratum sums of the third rule of the three-rule skeleton**, at every order: a run of
repetitions, each by either production, and one stop by any of three. Here the priced grammar
carries at the third rule the prescribed rows, of probability `θ_B/2` on each repeating production.
-/
theorem strataSum_two_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 2 (n + 1) β
      = (2 * ENNReal.ofReal (θB / 2) ^ β) ^ n * (3 * ENNReal.ofReal ((1 - θB) / 3) ^ β) := by
  have hQ : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have hstays : (∑ p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)),
      ENNReal.ofReal (P.output 2 p) ^ β) = 2 * ENNReal.ofReal (θB / 2) ^ β := by
    rw [Finset.sum_pair (by decide : stayTwoA ≠ stayTwoB), output_stayTwoA P hB,
      output_stayTwoB P hB, two_mul]
  have hexits : (∑ p ∈ ({exitTwoA, exitTwoB, exitTwoC} : Finset (skeleton.Production 2)),
      ENNReal.ofReal (P.output 2 p) ^ β) = 3 * ENNReal.ofReal ((1 - θB) / 3) ^ β := by
    rw [show ({exitTwoA, exitTwoB, exitTwoC} : Finset (skeleton.Production 2))
      = insert exitTwoA {exitTwoB, exitTwoC} from rfl,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide : exitTwoB ≠ exitTwoC),
      output_exitTwoA P hB, output_exitTwoB P hB, output_exitTwoC P hB]
    ring
  rw [SelfLoopCensus.strataSum_eq P.output (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β
    ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2))
    ({exitTwoA, exitTwoB, exitTwoC} : Finset (skeleton.Production 2))
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with h | h
      · rw [h]; exact mult_stayTwoA
      · rw [Finset.mem_singleton.1 h]; exact mult_stayTwoB)
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with h | h
      · rw [h]; exact mult_exitTwoA
      · rcases Finset.mem_insert.1 h with h' | h'
        · rw [h']; exact mult_exitTwoB
        · rw [Finset.mem_singleton.1 h']; exact mult_exitTwoC) cover_two n,
    hstays, hexits]

end Rows

/-! ### The census and the pressure of the start rule -/

/-- The real reading of a greatest of two values. -/
theorem coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = (a : EReal) ⊔ (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, sup_eq_right.2 (by exact_mod_cast h : (a : EReal) ≤ b)]
  · rw [max_eq_left h, sup_eq_left.2 (by exact_mod_cast h : (b : EReal) ≤ a)]

/-- A sum over the start rule's productions in the three-rule skeleton is the first term plus the
second. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : skeleton.Production 0 → M) :
    ∑ p, f p = f toOne + f toTwo :=
  Fin.sum_univ_two f

section Start

variable {θA θB : ℝ} (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3)

include hA hB in
/-- **The stratum sum of the start rule of the three-rule skeleton**, at every order and every size
at least two, is the sum of the two branches' stratum sums, each weighted by the row of the
production that enters it, raised to the order. Here the priced grammar carries the prescribed rows
at the second and third rules. -/
theorem strataSum_zero_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 0 (n + 2) β
      = (ENNReal.ofReal θA ^ β) ^ n *
          (ENNReal.ofReal (P.output 0 toOne) ^ β * ENNReal.ofReal (1 - θA) ^ β)
        + (2 * ENNReal.ofReal (θB / 2) ^ β) ^ n *
          (ENNReal.ofReal (P.output 0 toTwo) ^ β * (3 * ENNReal.ofReal ((1 - θB) / 3) ^ β)) := by
  have hQ : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have hprop := (Skeleton.isProperLaw_of_isDrawnRows hQ).1
  rw [SelfLoopCensus.strataSum_root_split P.output hprop β
      (by omega : 1 ≤ n + 2), sum_production_zero,
    SelfLoopCensus.tsum_offspring_single mult_toOne P.output β (n + 2 - 1),
    SelfLoopCensus.tsum_offspring_single mult_toTwo P.output β (n + 2 - 1),
    show n + 2 - 1 = n + 1 from rfl, strataSum_one_eq P hA β n, strataSum_two_eq P hB β n]
  ring

end Start

section Values

variable {θA θB : ℝ} (h0 : 0 < θB) (h1 : θB < θA) (h2 : θA < 1) (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3)

include h0 h1 h2 hA hB in
/-- **The pressure of the start rule of the three-rule skeleton at the order `β` is the greater of
the two branches' pressures**: the second rule contributes the affine `β·log θ_A`, the third
`log 2 + β·log (θ_B/2)`. Here the priced grammar carries the prescribed rows at the second and third
rules, with `0 < θ_B < θ_A < 1`. -/
theorem pressure_zero_eq (β : ℝ) :
    P.pressure 0 β
      = ((max (β * Real.log θA) (Real.log 2 + β * Real.log (θB / 2)) : ℝ) : EReal) := by
  have hθA : 0 < θA := lt_trans h0 h1
  have hθA' : 0 < 1 - θA := by linarith
  have hθB : 0 < θB / 2 := by linarith
  have hθB' : 0 < (1 - θB) / 3 := by linarith
  have hq0 : 0 < P.output 0 toOne := P.output_pos 0 toOne
  have hq1 : 0 < P.output 0 toTwo := P.output_pos 0 toTwo
  have hne : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ^ β ≠ 0 := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos hx β)
  have hnt : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ^ β ≠ ⊤ := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact ENNReal.ofReal_ne_top
  have hc₂ : (2 : ℝ≥0∞) * ENNReal.ofReal (θB / 2) ^ β ≠ 0 :=
    mul_ne_zero (by norm_num) (hne _ hθB)
  have hc₂' : (2 : ℝ≥0∞) * ENNReal.ofReal (θB / 2) ^ β ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (hnt _ hθB)
  have hd₂ : ENNReal.ofReal (P.output 0 toTwo) ^ β * (3 * ENNReal.ofReal ((1 - θB) / 3) ^ β)
      ≠ 0 := mul_ne_zero (hne _ hq1) (mul_ne_zero (by norm_num) (hne _ hθB'))
  have hd₂' : ENNReal.ofReal (P.output 0 toTwo) ^ β * (3 * ENNReal.ofReal ((1 - θB) / 3) ^ β)
      ≠ ⊤ := ENNReal.mul_ne_top (hnt _ hq1) (ENNReal.mul_ne_top (by norm_num) (hnt _ hθB'))
  have hlog₁ : ENNReal.log (ENNReal.ofReal θA ^ β) = ((β * Real.log θA : ℝ) : EReal) := by
    rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hθA, ← EReal.coe_mul]
  have hlog₂ : ENNReal.log ((2 : ℝ≥0∞) * ENNReal.ofReal (θB / 2) ^ β)
      = ((Real.log 2 + β * Real.log (θB / 2) : ℝ) : EReal) := by
    rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hθB,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.log_ofReal_of_pos (by norm_num),
      ← EReal.coe_mul, ← EReal.coe_add]
  rw [P.pressure_eq 0, skeleton.pressure_eq P.output 0 β,
    SelfLoopCensus.expGrowthSup_of_two_geometric (hne _ hθA) (hnt _ hθA)
      (mul_ne_zero (hne _ hq0) (hne _ hθA')) (ENNReal.mul_ne_top (hnt _ hq0) (hnt _ hθA'))
      hc₂ hc₂' hd₂ hd₂' (strataSum_zero_eq P hA hB β),
    hlog₁, hlog₂, ← coe_max]

end Values

/-! ### The census growth rate, the affine stretch, and the intercept -/

section Conclusions

variable {θA θB : ℝ} (h0 : 0 < θB) (h1 : θB < θA) (h2 : θA < 1) (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3)

include h0 h1 h2 hA hB in
/-- **The census of the start rule of the three-rule skeleton grows at the rate `log 2`**: the
non-rigid rule dominates the count. Here the priced grammar carries the prescribed rows at the
second and third rules, with `0 < θ_B < θ_A < 1`. -/
theorem censusGrowth_eq : P.censusGrowth 0 = ((Real.log 2 : ℝ) : EReal) := by
  rw [P.censusGrowth_eq 0, skeleton.censusGrowth_eq P.output 0, ← P.pressure_eq 0,
    pressure_zero_eq h0 h1 h2 P hA hB 0, zero_mul, zero_mul, add_zero,
    max_eq_right (le_of_lt (Real.log_pos (by norm_num)))]

include h0 h1 h2 hA hB in
/-- **The pressure of the start rule of the three-rule skeleton is affine near the order one**: the
rigid branch wins there, strictly. Here the priced grammar carries the prescribed rows at the second
and third rules, with `0 < θ_B < θ_A < 1`. -/
theorem eventually_realPressure_eq :
    ∀ᶠ β in 𝓝 (1 : ℝ), P.realPressure 0 β = β * Real.log θA := by
  have hθA : 0 < θA := lt_trans h0 h1
  have hθB : 0 < θB / 2 := by linarith
  have hcross : Real.log 2 < 1 * (Real.log θA - Real.log (θB / 2)) := by
    rw [one_mul, ← Real.log_div (ne_of_gt hθA) (ne_of_gt hθB)]
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hθB]
    linarith
  have hev : ∀ᶠ β in 𝓝 (1 : ℝ),
      Real.log 2 < β * (Real.log θA - Real.log (θB / 2)) :=
    ContinuousAt.eventually_lt continuousAt_const
      (continuousAt_id.mul continuousAt_const) hcross
  filter_upwards [hev] with β hβ
  rw [P.realPressure_eq 0, Skeleton.realPressure_apply, ← P.pressure_eq 0,
    pressure_zero_eq h0 h1 h2 P hA hB β, EReal.toReal_coe, max_eq_left]
  nlinarith [hβ]

include h0 h1 h2 hA hB in
/-- **The tangent intercept of the start rule of the three-rule skeleton at the order one
vanishes**: the pressure is affine there, so its tangent meets the value at order zero. Here the
priced grammar carries the prescribed rows at the second and third rules, with `0 < θ_B < θ_A < 1`.
-/
theorem tangentIntercept_eq_zero : P.tangentIntercept 0 1 = 0 := by
  have hev := eventually_realPressure_eq h0 h1 h2 P hA hB
  have hbase : HasDerivAt (fun y : ℝ => y * Real.log θA) (Real.log θA) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (Real.log θA)
  have hderiv : HasDerivAt (P.realPressure 0) (Real.log θA) 1 :=
    HasDerivAt.congr_of_eventuallyEq hbase hev
  have hone : P.realPressure 0 1 = Real.log θA := by
    have h := hev.self_of_nhds
    rw [h, one_mul]
  rw [P.tangentIntercept_eq 0, Skeleton.tangentIntercept_eq, ← P.realPressure_eq 0,
    ConvexPressure.gap_eq_of_hasDerivAt hderiv, hone]
  ring

end Conclusions

/-! ### The rows the witness prescribes -/

/-- The prescribed rows of the three-rule skeleton: the start rule splits evenly, the second rule
repeats with probability `θ_A`, the third repeats by either production with probability `θ_B/2`. The
rest of each repeating rule's probability is split evenly over its terminating productions. -/
noncomputable def rowsAll (θA θB : ℝ) : skeleton.ProdFun := fun R p =>
  if R = 0 then 1 / 2
  else if R = 1 then (if p.val = 0 then θA else 1 - θA)
  else (if p.val ≤ 1 then θB / 2 else (1 - θB) / 3)

/-- The prescribed rows at the second rule of the three-rule skeleton. -/
theorem rowsAll_one (θA θB : ℝ) (p : skeleton.Production 1) :
    rowsAll θA θB 1 p = if p.val = 0 then θA else 1 - θA := by
  rw [rowsAll, if_neg (by decide), if_pos rfl]

/-- The prescribed rows at the third rule of the three-rule skeleton. -/
theorem rowsAll_two (θA θB : ℝ) (p : skeleton.Production 2) :
    rowsAll θA θB 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3 := by
  rw [rowsAll, if_neg (by decide), if_neg (by decide)]

/-- The prescribed rows at the start rule of the three-rule skeleton. -/
theorem rowsAll_zero (θA θB : ℝ) (p : skeleton.Production 0) : rowsAll θA θB 0 p = 1 / 2 := by
  rw [rowsAll, if_pos rfl]

/-- A sum over the second rule's productions in the three-rule skeleton is its repeating term plus
its terminating term. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : skeleton.Production 1 → M) :
    ∑ p, f p = f stayOne + f exitOne :=
  Fin.sum_univ_two f

/-- A sum over the third rule's productions in the three-rule skeleton is its five terms. -/
theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : skeleton.Production 2 → M) :
    ∑ p, f p = f stayTwoA + f stayTwoB + f exitTwoA + f exitTwoB + f exitTwoC :=
  Fin.sum_univ_five f

section Law

variable {θA θB : ℝ} (h0 : 0 < θB) (h1 : θB < θA) (h2 : θA < 1)

include h0 h1 h2 in
/-- The prescribed rows of the three-rule skeleton are strictly positive. Here `0 < θ_B < θ_A < 1`.
-/
theorem rowsAll_pos : skeleton.IsPositiveLaw (rowsAll θA θB) := by
  intro R p
  rw [rowsAll]
  split_ifs <;> linarith

include h0 h1 h2 in
/-- The prescribed rows of the three-rule skeleton are a proper law. Here `0 < θ_B < θ_A < 1`. -/
theorem rowsAll_properLaw : skeleton.IsProperLaw (rowsAll θA θB) := by
  refine ⟨fun R p => le_of_lt (rowsAll_pos h0 h1 h2 R p), fun R => ?_⟩
  rcases (by omega : R.val = 0 ∨ R.val = 1 ∨ R.val = 2) with h | h | h
  · rw [Fin.ext h (b := 0), sum_production_zero, rowsAll_zero, rowsAll_zero]
    norm_num
  · rw [Fin.ext h (b := 1), sum_production_one, rowsAll_one, rowsAll_one]
    norm_num [stayOne, exitOne]
  · rw [Fin.ext h (b := 2), sum_production_two, rowsAll_two, rowsAll_two, rowsAll_two, rowsAll_two,
      rowsAll_two]
    norm_num [stayTwoA, stayTwoB, exitTwoA, exitTwoB, exitTwoC]
    ring

include h0 h1 h2 in
/-- The prescribed rows of the three-rule skeleton are subcritical: the start rule is entered once,
and each of the other two repeats itself with probability strictly below one. Here
`0 < θ_B < θ_A < 1`. -/
theorem rowsAll_subcritical : skeleton.IsSubcriticalLaw (rowsAll θA θB) := by
  have hpos := rowsAll_pos h0 h1 h2
  refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt
    (fun R p => le_of_lt (hpos R p)) (d := ![2, 1, 1]) (fun R => ?_) (fun R => ?_)
  · rcases (by omega : R.val = 0 ∨ R.val = 1 ∨ R.val = 2) with h | h | h
    · rw [Fin.ext h (b := 0)]
      norm_num
    · rw [Fin.ext h (b := 1)]
      norm_num
    · rw [Fin.ext h (b := 2)]
      simp
  · have hswap : (skeleton.meanMatrix (rowsAll θA θB)).mulVec ![2, 1, 1] R
        = ∑ p : skeleton.Production R,
            rowsAll θA θB R p * ∑ S : Fin 3, (skeleton.mult R p S : ℝ) * ![2, 1, 1] S := by
      rw [Matrix.mulVec, dotProduct]
      simp only [Skeleton.meanMatrix_apply, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hsingle : ∀ (T : Fin 3) (p : skeleton.Production R),
        (∀ S, skeleton.mult R p S = if S = T then 1 else 0) →
        (∑ S : Fin 3, (skeleton.mult R p S : ℝ) * ![2, 1, 1] S) = ![2, 1, 1] T := by
      intro T p hp
      rw [Finset.sum_congr rfl fun S _ => by rw [hp S]]
      simp
    have hzero : ∀ p : skeleton.Production R, (∀ S, skeleton.mult R p S = 0) →
        (∑ S : Fin 3, (skeleton.mult R p S : ℝ) * ![2, 1, 1] S) = 0 := by
      intro p hp
      rw [Finset.sum_congr rfl fun S _ => by rw [hp S]]
      simp
    rcases (by omega : R.val = 0 ∨ R.val = 1 ∨ R.val = 2) with h | h | h
    · rw [Fin.ext h (b := 0)] at hswap hsingle hzero ⊢
      rw [hswap, sum_production_zero, hsingle 1 toOne (fun S => by rw [mult_toOne]),
        hsingle 2 toTwo (fun S => by rw [mult_toTwo]), rowsAll_zero, rowsAll_zero]
      norm_num [Matrix.cons_val_two]
    · rw [Fin.ext h (b := 1)] at hswap hsingle hzero ⊢
      rw [hswap, sum_production_one, hsingle 1 stayOne (fun S => by rw [mult_stayOne]),
        hzero exitOne (fun S => by rw [mult_exitOne]), rowsAll_one, rowsAll_one]
      norm_num [stayOne, exitOne]
      linarith
    · rw [Fin.ext h (b := 2)] at hswap hsingle hzero ⊢
      rw [hswap, sum_production_two, hsingle 2 stayTwoA (fun S => by rw [mult_stayTwoA]),
        hsingle 2 stayTwoB (fun S => by rw [mult_stayTwoB]),
        hzero exitTwoA (fun S => by rw [mult_exitTwoA]),
        hzero exitTwoB (fun S => by rw [mult_exitTwoB]),
        hzero exitTwoC (fun S => by rw [mult_exitTwoC]), rowsAll_two, rowsAll_two]
      norm_num [stayTwoA, stayTwoB, Matrix.cons_val_two]
      linarith

end Law

/-! ### The witness, assembled -/

/-- **The curvature hypothesis on the tangent intercept cannot be dropped.** On the three-rule
skeleton, at rows making the second rule repeat with probability `θ_A` and the third repeat by
either of two productions with probability `θ_B/2` each, with `0 < θ_B < θ_A < 1`, the pressure is
the greater of the two branches' pressures; its census growth rate is `log 2`, strictly positive,
yet the pressure is affine near the order one and its tangent intercept there vanishes. -/
theorem tied_branch_intercept_witness (θA θB : ℝ) (h0 : 0 < θB) (h1 : θB < θA) (h2 : θA < 1) :
    (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
        (∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA) ∧
        ∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3) ∧
    ∀ P : skeleton.PricedGrammar,
      (∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA) →
      (∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3) →
      (∀ β : ℝ, P.pressure 0 β =
        ((max (β * Real.log θA) (Real.log 2 + β * Real.log (θB / 2)) : ℝ) : EReal)) ∧
      P.censusGrowth 0 = ((Real.log 2 : ℝ) : EReal) ∧
      (∀ᶠ β in 𝓝 (1 : ℝ), P.realPressure 0 β = β * Real.log θA) ∧
      P.tangentIntercept 0 1 = 0 := by
  refine ⟨fun γ hγ => ?_, fun P hA hB => ⟨fun β => pressure_zero_eq h0 h1 h2 P hA hB β,
    censusGrowth_eq h0 h1 h2 P hA hB, eventually_realPressure_eq h0 h1 h2 P hA hB,
    tangentIntercept_eq_zero h0 h1 h2 P hA hB⟩⟩
  obtain ⟨P, hcharge, hout⟩ := Skeleton.exists_pricedGrammar_charge_output
    skeleton_productive hγ (rowsAll_properLaw h0 h1 h2) (rowsAll_pos h0 h1 h2)
    (rowsAll_subcritical h0 h1 h2)
  exact ⟨P, hcharge, fun p => by rw [hout, rowsAll_one], fun p => by rw [hout, rowsAll_two]⟩

end TiedBranchWitness

end PricedGrammars
