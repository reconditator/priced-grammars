/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Pricing.ComponentPassSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Pointwise positivity of the left intercept does not force linear discovery

Along a family of grammars whose decay rates vanish, a uniform positive lower bound on the left
tangent intercept pushes the discovery exponent to one
(`Skeleton.tendsto_discoveryExponent_atTop_one`). This file shows that the bound must be
uniform: positivity of the intercept at each member of the family is not enough.

The skeleton is one rule with two productions repeating it and one terminating it
(`SlopeGapWitness.skeleton`). For `0 < ε < 1/2` the prescribed rows are `a = 1 − ε − δ` and
`δ = e^{−1/ε²}` on the two repeating productions and `ε` on the terminating one. The census of
this rule is a product over strata, so the pressure is `log(a^β + δ^β)` in closed form, and every
quantity read off it is explicit: the decay rate `−log(1 − ε)`, the census growth `log 2`, the left
intercept the Shannon entropy of `(a, δ)/(1 − ε)` — positive for each `ε` — and a discovery
exponent at most one half, because `√a + √δ < 1`. As `ε` tends to zero the decay rate and the
left intercept tend to zero, and so does the discovery exponent: the second repeating row is so
small that `a^β + δ^β < 1` at every fixed positive order once `ε` is small.

## Main definitions

* `PointwiseInterceptWitness.law` — the prescribed rows `(1 − ε − e^{−1/ε²}, e^{−1/ε²}, ε)`.

## Main results

* `PointwiseInterceptWitness.pointwise_witness` — for `0 < ε < 1/2`, at every strictly positive
  charge a priced grammar on the skeleton has the prescribed rows as its output; at those rows
  the pressure, decay rate, left intercept (and its positivity), census growth, the bound
  `√a + √δ < 1` and the bound one half on the discovery exponent hold as above; and along
  `ε → 0⁺` the decay rate, the left intercept and the discovery exponent tend to zero.
* `PointwiseInterceptWitness.pressure_eq`, `PointwiseInterceptWitness.leftTangentIntercept_eq`,
  `PointwiseInterceptWitness.discoveryExponent_le` — the closed forms and the order bound, each
  for `0 < ε < 1/2`.

## Modeling decisions

* The family `ε_k ↓ 0` is read as the real parameter `ε ∈ (0, 1/2)` with limits along the filter
  `𝓝[>] 0`; every sequence decreasing to zero inherits them.
* The prescribed rows are not edited into the grammar: they are the output of the pricing at a
  share vector chosen for each strictly positive charge
  (`Skeleton.exists_pricedGrammar_charge_output`), since they are a proper, strictly
  positive, subcritical law. Every quantity of the file depends on the rows only, so it is stated
  at the rows (`skeleton.pressure (law ε)` and its readings), from the one rule.
* The decay rate, census growth and pressure are `EReal` values, as in their definitions; the left
  intercept is real.

## Scope

* This is a labelled witness on one hand-built skeleton and one family of rows, showing that a
  hypothesis cannot be weakened; it is not a statement about a class of grammars.
* The upper bound on the discovery exponent is one half at each `ε`, and its limit is zero; no
  closed form of the discovery exponent itself is given.
* Only `0 < ε < 1/2` is treated; the threshold `1/2` is a convenient one on which the first
  repeating row is positive (`PointwiseInterceptWitness.law_pos`) and `4·e^{−1/ε²} < ε²`
  (`PointwiseInterceptWitness.four_mul_exp_lt_sq`), not a sharp one.

## Tags

witness
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace PointwiseInterceptWitness

open SlopeGapWitness InformationTheory.EntropyRate ProbabilityTheory.QuasiPower

/-- **The prescribed rows of the witness family**: on one rule with two repeating productions and
one terminating production, the first repeating production carries `1 − ε − e^{−1/ε²}`, the second
`e^{−1/ε²}` and the terminating one `ε`. For `0 < ε < 1/2` they are the output of a priced grammar
at every strictly positive charge (`pointwise_witness`). -/
def law (ε : ℝ) : skeleton.ProdFun :=
  fun (_ : Unit) (p : Fin 3) =>
    if p.val = 0 then 1 - ε - Real.exp (-1 / ε ^ 2)
    else if p.val = 1 then Real.exp (-1 / ε ^ 2) else ε

/-- The vanishing row of the witness family is far below the square of the terminating row:
`4·e^{−1/ε²} < ε²` for `0 < ε < 1/2`. -/
theorem four_mul_exp_lt_sq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    4 * Real.exp (-1 / ε ^ 2) < ε ^ 2 := by
  have he2 : 0 < ε ^ 2 := by positivity
  set x := 1 / ε ^ 2 with hxdef
  have hx : 4 < x := by
    rw [hxdef, lt_div_iff₀ he2]
    nlinarith
  have hy := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith)
  have hsq : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hbig : 4 * x < Real.exp x := by
    rw [hsq]
    nlinarith
  have hneg : -1 / ε ^ 2 = -x := by rw [hxdef, neg_div]
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos x)]
  have : ε ^ 2 * x = 1 := by rw [hxdef]; field_simp
  nlinarith

/-- For `0 < ε < 1/2` the vanishing row `e^{−1/ε²}` of the witness family is below a sixteenth; with
the terminating row `ε` below one half, the first repeating row is then positive
(`PointwiseInterceptWitness.law_pos`). -/
theorem exp_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : Real.exp (-1 / ε ^ 2) < 1 / 16 := by
  have h := four_mul_exp_lt_sq h0 h1
  nlinarith

/-- The rows of the witness family are strictly positive for `0 < ε < 1/2`. -/
theorem law_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : skeleton.IsPositiveLaw (law ε) := by
  have hδ := exp_lt h0 h1
  have hδ0 := Real.exp_pos (-1 / ε ^ 2)
  intro R p
  fin_cases p <;> simp [law] <;> linarith

/-- The rows of the witness family are a proper law and are subcritical for `0 < ε < 1/2`. -/
theorem law_law {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    skeleton.IsProperLaw (law ε) ∧ skeleton.IsSubcriticalLaw (law ε) := by
  have hpos := law_pos h0 h1
  have hsum : ∀ R : Unit, ∑ p : skeleton.Production (), law ε R p = 1 := by
    intro R
    rw [Fin.sum_univ_three]
    simp [law]
  refine ⟨⟨fun R p => le_of_lt (hpos R p), fun R => hsum R⟩, ?_⟩
  refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt
    (fun R p => le_of_lt (hpos R p)) (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
  have hentry : (skeleton.meanMatrix (law ε)).mulVec (fun _ => 1) R = 1 - ε := by
    rw [Matrix.mulVec]
    simp only [dotProduct, Skeleton.meanMatrix_apply, Finset.univ_unique,
      Finset.sum_singleton, mul_one]
    rw [Fin.sum_univ_three]
    simp [law]
  rw [hentry]
  linarith

/-- The rows of the witness family are priced rows for `0 < ε < 1/2`. -/
theorem law_isDrawnRows {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Skeleton.IsDrawnRows skeleton (law ε) :=
  Skeleton.isDrawnRows_of_laws
    (law_law h0 h1).1 (law_pos h0 h1) (law_law h0 h1).2

/-- **The pressure of the witness family** for `0 < ε < 1/2` is the logarithm of the sum of the two
repeating rows raised to the order. -/
theorem pressure_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (β : ℝ) :
    skeleton.pressure (law ε) () β =
      ((Real.log ((1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β) : ℝ) :
        EReal) := by
  have hpos := law_pos h0 h1
  have ha : 0 < 1 - ε - Real.exp (-1 / ε ^ 2) := hpos () 0
  have hd : 0 < Real.exp (-1 / ε ^ 2) := Real.exp_pos _
  have l0 : law ε () 0 = 1 - ε - Real.exp (-1 / ε ^ 2) := rfl
  have l1 : law ε () 1 = Real.exp (-1 / ε ^ 2) := rfl
  have l2 : law ε () 2 = ε := rfl
  have hct : (∑ p ∈ ({0, 1} : Finset (skeleton.Production ())),
      ENNReal.ofReal (law ε () p) ^ β)
      = ENNReal.ofReal ((1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β) := by
    rw [Finset.sum_pair (by decide : (0 : skeleton.Production ()) ≠ 1), l0, l1,
      ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hd,
      ← ENNReal.ofReal_add (Real.rpow_nonneg ha.le β) (Real.rpow_nonneg hd.le β)]
  have hdt : (∑ p ∈ ({2} : Finset (skeleton.Production ())), ENNReal.ofReal (law ε () p) ^ β)
      = ENNReal.ofReal (ε ^ β) := by
    rw [Finset.sum_singleton, l2, ENNReal.ofReal_rpow_of_pos h0]
  have hsum : (0 : ℝ) < (1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β := by
    have := Real.rpow_pos_of_pos ha β
    have := Real.rpow_pos_of_pos hd β
    linarith
  rw [SelfLoopCensus.pressure_eq_log (law ε)
        (Skeleton.isProperLaw_of_isDrawnRows (law_isDrawnRows h0 h1)).1 β
      ({0, 1} : Finset (skeleton.Production ())) ({2} : Finset (skeleton.Production ()))
      (fun p hp => stay_mem hp) (fun p hp => exit_mem hp) cover
      (by rw [hct]; exact ENNReal.ofReal_ne_zero_iff.2 hsum)
      (by rw [hct]; exact ENNReal.ofReal_ne_top)
      (by rw [hdt]; exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos h0 β))
      (by rw [hdt]; exact ENNReal.ofReal_ne_top), hct,
    ENNReal.log_ofReal_of_pos hsum]

/-- The real pressure of the witness family for `0 < ε < 1/2` is the logarithm of the rate sum of
its two repeating rows. -/
theorem realPressure_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    skeleton.realPressure (law ε) () =
      logRateSum ![1 - ε - Real.exp (-1 / ε ^ 2), Real.exp (-1 / ε ^ 2)] := by
  funext β
  rw [Skeleton.realPressure_apply, pressure_eq h0 h1, EReal.toReal_coe, logRateSum,
    gradedSum, Fin.sum_univ_two]
  rfl

/-- **The left intercept of the witness family** for `0 < ε < 1/2` is the entropy of the two
repeating rows normalised to sum to one. -/
theorem leftTangentIntercept_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    skeleton.leftTangentIntercept (law ε) () =
      Real.negMulLog ((1 - ε - Real.exp (-1 / ε ^ 2)) / (1 - ε)) +
        Real.negMulLog (Real.exp (-1 / ε ^ 2) / (1 - ε)) := by
  set r : Fin 2 → ℝ := ![1 - ε - Real.exp (-1 / ε ^ 2), Real.exp (-1 / ε ^ 2)] with hr
  have hrpos : ∀ j, 0 < r j := by
    intro j
    fin_cases j
    · exact law_pos h0 h1 () 0
    · exact Real.exp_pos _
  have hd := hasDerivAt_logRateSum hrpos 1
  have hgap : ConvexPressure.gapLeft (logRateSum r) 1 = ConvexPressure.gap (logRateSum r) 1 := by
    rw [ConvexPressure.gapLeft, ConvexPressure.gap,
      ConvexPressure.leftDeriv_eq_of_hasDerivAt hd,
      ConvexPressure.rightDeriv_eq_of_hasDerivAt hd]
  have hsum : gradedSum r 1 = 1 - ε := by
    rw [gradedSum, Fin.sum_univ_two]
    simp [hr]
  rw [Skeleton.leftTangentIntercept_eq, realPressure_eq h0 h1, ← hr, hgap,
    gap_logRateSum hrpos, entropy, Fin.sum_univ_two, tiltMass, tiltMass, hsum]
  simp only [Real.negMulLog, hr, Real.rpow_one]
  simp
  ring

/-- The left intercept of the witness family is positive for `0 < ε < 1/2`. -/
theorem leftTangentIntercept_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    0 < skeleton.leftTangentIntercept (law ε) () := by
  set r : Fin 2 → ℝ := ![1 - ε - Real.exp (-1 / ε ^ 2), Real.exp (-1 / ε ^ 2)] with hr
  have hrpos : ∀ j, 0 < r j := by
    intro j
    fin_cases j
    · exact law_pos h0 h1 () 0
    · exact Real.exp_pos _
  have hd := hasDerivAt_logRateSum hrpos 1
  rw [Skeleton.leftTangentIntercept_eq, realPressure_eq h0 h1, ← hr, ConvexPressure.gapLeft,
    ConvexPressure.leftDeriv_eq_of_hasDerivAt hd,
    ← ConvexPressure.rightDeriv_eq_of_hasDerivAt hd, ← ConvexPressure.gap, gap_logRateSum hrpos]
  exact entropy_tiltMass_pos hrpos (by simp) 1

/-- The decay rate of the witness family is `−log(1 − ε)`, for `0 < ε < 1/2`. -/
theorem sizeDecayRate_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    skeleton.sizeDecayRate (law ε) () = ((-Real.log (1 - ε) : ℝ) : EReal) := by
  rw [Skeleton.sizeDecayRate_eq, pressure_eq h0 h1, Real.rpow_one, Real.rpow_one,
    ← EReal.coe_neg]
  ring_nf

/-- The census of the witness family grows at the rate `log 2` for `0 < ε < 1/2`. -/
theorem censusGrowth_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    skeleton.censusGrowth (law ε) () = ((Real.log 2 : ℝ) : EReal) := by
  rw [Skeleton.censusGrowth_eq, pressure_eq h0 h1, Real.rpow_zero, Real.rpow_zero]
  norm_num

/-- The square roots of the two repeating rows of the witness family sum to less than one for
`0 < ε < 1/2`. -/
theorem sqrt_add_sqrt_lt_one {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Real.sqrt (1 - ε - Real.exp (-1 / ε ^ 2)) + Real.sqrt (Real.exp (-1 / ε ^ 2)) < 1 := by
  have h4 := four_mul_exp_lt_sq h0 h1
  have ha : 0 < 1 - ε - Real.exp (-1 / ε ^ 2) := law_pos h0 h1 () 0
  have hd : 0 < Real.exp (-1 / ε ^ 2) := Real.exp_pos _
  set a := 1 - ε - Real.exp (-1 / ε ^ 2) with hadef
  set δ := Real.exp (-1 / ε ^ 2) with hδdef
  have hs := Real.sq_sqrt ha.le
  have ht := Real.sq_sqrt hd.le
  have hs0 := Real.sqrt_nonneg a
  have ht0 := Real.sqrt_nonneg δ
  have hprod : (2 * (Real.sqrt a * Real.sqrt δ)) ^ 2 < ε ^ 2 := by
    have : (2 * (Real.sqrt a * Real.sqrt δ)) ^ 2 = 4 * a * δ := by
      rw [mul_pow, mul_pow, hs, ht]; ring
    rw [this]
    nlinarith
  have h2 : 2 * (Real.sqrt a * Real.sqrt δ) < ε :=
    abs_lt_of_sq_lt_sq' hprod h0.le |>.2
  nlinarith

/-- A nonnegative order at which the two repeating rows raised to it sum to less than one bounds the
discovery exponent of the witness family, for `0 < ε < 1/2`. -/
theorem discoveryExponent_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : (1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β < 1) :
    skeleton.discoveryExponent (law ε) () ≤ β := by
  have ha : 0 < 1 - ε - Real.exp (-1 / ε ^ 2) := law_pos h0 h1 () 0
  have hd : 0 < Real.exp (-1 / ε ^ 2) := Real.exp_pos _
  have hsum : (0 : ℝ) < (1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β := by
    have := Real.rpow_pos_of_pos ha β
    have := Real.rpow_pos_of_pos hd β
    linarith
  rw [Skeleton.discoveryExponent_eq_sInf_pressure_neg
    (law_isDrawnRows h0 h1) ()]
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨hβ, ?_⟩
  rw [pressure_eq h0 h1, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact Real.log_neg hsum hlt

/-- The discovery exponent of the witness family is at most one half for `0 < ε < 1/2`. -/
theorem discoveryExponent_le_half {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    skeleton.discoveryExponent (law ε) () ≤ 1 / 2 := by
  have ha : 0 ≤ 1 - ε - Real.exp (-1 / ε ^ 2) := (law_pos h0 h1 () 0).le
  refine discoveryExponent_le h0 h1 (by norm_num) ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact sqrt_add_sqrt_lt_one h0 h1

/-- At a fixed order in `(0, 1]` the two repeating rows raised to it sum to less than one once
`ε < β/2`, for the witness family at `0 < ε < 1/2`: the first falls short of one by about `βε`, the
second is below `2ε⁴/β²`. -/
theorem rpow_add_rpow_lt_one {ε β : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hεβ : ε < β / 2) :
    (1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β < 1 := by
  have ha : 0 ≤ 1 - ε - Real.exp (-1 / ε ^ 2) := (law_pos h0 h1 () 0).le
  have hd : 0 < Real.exp (-1 / ε ^ 2) := Real.exp_pos _
  have hfirst : (1 - ε - Real.exp (-1 / ε ^ 2)) ^ β ≤ 1 - β * ε := by
    calc (1 - ε - Real.exp (-1 / ε ^ 2)) ^ β ≤ (1 + -ε) ^ β :=
          Real.rpow_le_rpow ha (by linarith) hβ0.le
      _ ≤ 1 + β * -ε := rpow_one_add_le_one_add_mul_self (by linarith) hβ0.le hβ1
      _ = 1 - β * ε := by ring
  have he2 : 0 < ε ^ 2 := by positivity
  set y := β / ε ^ 2 with hydef
  have hy0 : 0 ≤ y := by positivity
  have hsecond : Real.exp (-1 / ε ^ 2) ^ β = Real.exp (-y) := by
    rw [← Real.exp_mul, hydef]
    ring_nf
  have hq := Real.quadratic_le_exp_of_nonneg hy0
  have hkey : 1 < β * ε * (y ^ 2 / 2) := by
    have hval : β * ε * (y ^ 2 / 2) = β ^ 3 / (2 * ε ^ 3) := by
      rw [hydef]; field_simp
    rw [hval, lt_div_iff₀ (by positivity)]
    have : (2 * ε) ^ 3 < β ^ 3 := by
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hexp : Real.exp (-y) < β * ε := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos y)]
    have hy2 : y ^ 2 / 2 ≤ Real.exp y := by nlinarith
    have hbe : 0 < β * ε := by positivity
    nlinarith
  rw [hsecond]
  linarith

/-- The vanishing row `e^{−1/ε²}` of the witness family tends to zero as the terminating row `ε`
tends to zero from above. -/
theorem tendsto_exp_neg_inv_sq :
    Tendsto (fun ε : ℝ => Real.exp (-1 / ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact pow_pos (show (0 : ℝ) < ε from hε) 2
  have hinv := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hsq
  have hneg := tendsto_neg_atTop_atBot.comp hinv
  refine (Real.tendsto_exp_atBot.comp hneg).congr fun ε => ?_
  simp [neg_div]

/-- **Pointwise positivity of the left intercept does not force linear discovery.** On one rule with
two repeating productions and one terminating production, the rows `(a, δ, ε)` of the witness
family, `a = 1 − ε − e^{−1/ε²}` and `δ = e^{−1/ε²}`, for `0 < ε < 1/2` are the output of a priced
grammar at every strictly positive charge; their pressure at every real order `β` is
`log(a^β + δ^β)`, their decay rate `−log(1 − ε)`, their left intercept the positive entropy of the
two repeating rows normalised, their census growth `log 2`, and their discovery exponent at most one
half; as `ε` tends to zero from above, the decay rate, the left intercept and the discovery exponent
all tend to zero. -/
theorem pointwise_witness :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ γ : skeleton.ProdFun,
      skeleton.IsPositiveCharge γ →
        ∃ P : skeleton.PricedGrammar, P.charge = γ ∧ P.output = law ε) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ β : ℝ, skeleton.pressure (law ε) () β =
        ((Real.log ((1 - ε - Real.exp (-1 / ε ^ 2)) ^ β + Real.exp (-1 / ε ^ 2) ^ β) : ℝ) :
          EReal)) ∧
      skeleton.sizeDecayRate (law ε) () = ((-Real.log (1 - ε) : ℝ) : EReal) ∧
      skeleton.leftTangentIntercept (law ε) () =
        Real.negMulLog ((1 - ε - Real.exp (-1 / ε ^ 2)) / (1 - ε)) +
          Real.negMulLog (Real.exp (-1 / ε ^ 2) / (1 - ε)) ∧
      0 < skeleton.leftTangentIntercept (law ε) () ∧
      skeleton.censusGrowth (law ε) () = ((Real.log 2 : ℝ) : EReal) ∧
      Real.sqrt (1 - ε - Real.exp (-1 / ε ^ 2)) + Real.sqrt (Real.exp (-1 / ε ^ 2)) < 1 ∧
      skeleton.discoveryExponent (law ε) () ≤ 1 / 2) ∧
    Tendsto (fun ε => skeleton.sizeDecayRate (law ε) ()) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => skeleton.leftTangentIntercept (law ε) ()) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => skeleton.discoveryExponent (law ε) ()) (𝓝[>] 0) (𝓝 0) := by
  have hev := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  have hden : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ => 1 - ε) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  refine ⟨fun ε hε γ hγ => ?_, fun ε hε => ?_, ?_, ?_, ?_⟩
  · exact Skeleton.exists_pricedGrammar_charge_output skeleton_productive
      hγ (law_law hε.1 hε.2).1 (law_pos hε.1 hε.2) (law_law hε.1 hε.2).2
  · exact ⟨pressure_eq hε.1 hε.2, sizeDecayRate_eq hε.1 hε.2,
      leftTangentIntercept_eq hε.1 hε.2, leftTangentIntercept_pos hε.1 hε.2,
      censusGrowth_eq hε.1 hε.2, sqrt_add_sqrt_lt_one hε.1 hε.2,
      discoveryExponent_le_half hε.1 hε.2⟩
  · have hc : Tendsto (fun ε : ℝ => -Real.log (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hden).neg
    have hcoe := EReal.tendsto_coe.2 hc
    rw [EReal.coe_zero] at hcoe
    refine hcoe.congr' ?_
    filter_upwards [hev] with ε hε
    exact (sizeDecayRate_eq hε.1 hε.2).symm
  · have hδ := tendsto_exp_neg_inv_sq
    have hA : Tendsto (fun ε : ℝ => (1 - ε - Real.exp (-1 / ε ^ 2)) / (1 - ε)) (𝓝[>] 0)
        (𝓝 1) := by
      have h := (hden.sub hδ).div hden one_ne_zero
      simp only [sub_zero, div_one] at h
      exact h
    have hB : Tendsto (fun ε : ℝ => Real.exp (-1 / ε ^ 2) / (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
      have h := hδ.div hden one_ne_zero
      simp only [zero_div] at h
      exact h
    have hsum := ((Real.continuous_negMulLog.tendsto 1).comp hA).add
      ((Real.continuous_negMulLog.tendsto 0).comp hB)
    simp only [Real.negMulLog_one, Real.negMulLog_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hev] with ε hε
    exact (leftTangentIntercept_eq hε.1 hε.2).symm
  · refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [hev] with ε hε
      exact lt_of_lt_of_le hb (PricedDiscoveryLaw.discoveryExponent_nonneg
        (law_isDrawnRows hε.1 hε.2) ())
    · set β := min (b / 2) 1 with hβdef
      have hβ0 : 0 < β := lt_min (by linarith) one_pos
      have hβ1 : β ≤ 1 := min_le_right _ _
      have hβb : β < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (β / 2) by
        positivity)] with ε hε
      have h1 : ε < 1 / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have h2 : ε < β / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact lt_of_le_of_lt (discoveryExponent_le hε.1 h1 hβ0.le
        (rpow_add_rpow_lt_one hε.1 h1 hβ0 hβ1 h2)) hβb

end PointwiseInterceptWitness

end PricedGrammars
