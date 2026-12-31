/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConductanceSeries
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Countable.NewtonPolicy
import PricedGrammars.Countable.PricingMap

/-!
# The bracket and the conductance series

On a countable skeleton (any number of references in a production, a rule referred to several times,
rules that return, any number of productions at a rule), at a positive charge `γ`, unnormalised
shares `m` and under the positive rule floor, the iterates of the charged operator `Φ_m` from zero
and from `∞` bracket the solved charges, and the gap between the iterates from zero and from any
start `v` closes at the rate of the conductance series `Σ_k 1/c_k(R)`: at every `N` and every rule
`R`, `(1 − Φ_m^N(0)(R)/Φ_m^N(v)(R))²·Σ_{k<N} 1/c_k(R) ≤ Φ_m^N(0)(R) ≤ Γ̄(R)`, with `Γ̄` the least
fixed point. At `v = ∞` both iterates and the terms `c_k` are read off the charges and the shares,
so the relative width of the bracket at depth `N` is at most `(Γ̄(R)/Σ_{k<N} 1/c_k(R))^{1/2}`.

The bound comes from a Cauchy–Schwarz comparison along the iterates: one step of the bracket
closes through the mean matrix of the row `m_p·(Φ_m(y)(R)/γ_y(p))·(Φ_m(z)(R)/γ_z(p))`, which sits
between the tangent rows at the two iterates; the tangent terms of the iterates from zero add up
to at most the iterate, and the tangent map at the upper iterate is bounded by the terms of the
conductance series.

## Main results

* `PricedGrammars.CountableSkeleton.sq_one_sub_iterate_div_iterate_mul_sum_le` — for every start
  `v ∈ [0, ∞]^V`: `(1 − Φ_m^N(0)(R)/Φ_m^N(v)(R))²·Σ_{k<N} 1/c_k(R) ≤ Φ_m^N(0)(R)`.
* `PricedGrammars.CountableSkeleton.sq_one_sub_iterate_div_iterate_top_mul_sum_le_chargedLfp` —
  the case `v = ∞`, against the least fixed point:
  `(1 − Φ_m^N(0)(R)/Φ_m^N(∞)(R))²·Σ_{k<N} 1/c_k(R) ≤ Γ̄(R)`.
* `PricedGrammars.CountableSkeleton.sq_one_sub_iterate_div_iterate_mul_sum_le_of_ne_top` — the
  same for a start finite at every rule, the form the general one is the limit of.
* `PricedGrammars.CountableSkeleton.two_mul_iterate_sub_iterate_le` — the Cauchy–Schwarz
  comparison along the iterates, at one term.
* `PricedGrammars.CountableSkeleton.sum_range_le_iterate_zero` — the tangent terms of the iterates
  from zero add up to at most the iterate.
* `PricedGrammars.CountableSkeleton.chargedPhiAtShares_sub_le_meanMatrix_smul_sub` — one step of
  the bracket through the mean matrix of the row between the two tangent rows.
* `PricedGrammars.CountableSkeleton.tangentMap_smul_sq_mul_conductanceTerm_le`,
  `PricedGrammars.CountableSkeleton.two_mul_le_tangentConst_add_sq_mul_conductanceTerm_zero` —
  the comparisons with the terms of the conductance series at any finite vector.
* `PricedGrammars.CountableSkeleton.chargedPhiAtShares_pos_of_hasPositiveRuleFloor`,
  `PricedGrammars.CountableSkeleton.iterate_chargedPhiAtShares_ne_top` — under the positive rule
  floor the charged operator is positive; at unnormalised shares the iterates of a finite vector are
  finite.

## Modeling decisions

* Values are in `[0, ∞]`: a term `c_k(R)` may be `0` (its inverse is `∞`) or `∞` (its inverse is
  `0`), and `Φ_m^N(v)(R)` may be `∞` (the ratio is then `0`); the inequalities hold as stated with
  these conventions. Every sum is a series, so a rule may have infinitely many productions.
* The charge is positive on every production (`CountableSkeleton.IsPositiveCharge`), the shares are
  finite and positive (`CountableSkeleton.IsUnnormalizedShares`), and the rule floor
  `Σ_p m_p/γ(p)` is finite at every rule (`CountableSkeleton.HasPositiveRuleFloor`). The least
  fixed point is not asked to be a solved charge, and the grammar is not asked to be productive.
* The partial sum runs over `k < N`: the depth-`N` bracket reads the first `N` terms.
* The general start is reached from the finite starts `min(v, j)` through the continuity of the
  charged operator along increasing sequences under the positive rule floor
  (`CountableSkeleton.chargedPhiAtShares_iSup`).

## Scope

* No computability statement is made here: the computable modulus on a computable presentation
  is not stated in this module.
* The bound is sufficient for the bracket to close where the conductance series diverges; no
  converse is claimed.
* The charge is asked positive on every production; the form with positivity on the productions
  reachable from a start is not stated here.

## Tags

conductance series, bracket, iterates of the charged operator, rate, Cauchy–Schwarz inequality,
countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Under the positive rule floor the charged operator is positive**: at every vector and every
rule, `Φ_m(x)(R) > 0`. -/
theorem chargedPhiAtShares_pos_of_hasPositiveRuleFloor (hRF : G.HasPositiveRuleFloor γ m)
    (x : V → ℝ≥0∞) (R : V) : 0 < G.chargedPhiAtShares γ m x R := by
  rw [chargedPhiAtShares_apply, ENNReal.inv_pos]
  exact ne_top_of_le_ne_top (hRF R)
    (ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left (le_prodCharge γ x p) _)

/-- **The iterates of a finite vector are finite**: at unnormalised shares, if `v` is finite at
every rule, so is `Φ_m^n(v)` for every `n`. -/
theorem iterate_chargedPhiAtShares_ne_top (hm : G.IsUnnormalizedShares m) {v : V → ℝ≥0∞}
    (hv : ∀ S, v S ≠ ⊤) (n : ℕ) (S : V) : (G.chargedPhiAtShares γ m)^[n] v S ≠ ⊤ := by
  induction n generalizing S with
  | zero => exact hv S
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact chargedPhiAtShares_ne_top hm ih S

/-- **The first step of the comparison, at any vector.** At unnormalised shares, a vector `y` finite
at every rule, a rule `S` with `Φ_m(y)(S) > 0`, and any finite positive `b`: at every finite
positive `t`, `2b ≤ t·τ_y(S) + t⁻¹·b²·c₀(S)`, with `τ_y` the tangent constant at `y` and `c₀` the
first term of the conductance series. Here `γ` is a positive charge. -/
theorem two_mul_le_tangentConst_add_sq_mul_conductanceTerm_zero (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ≥0∞} (hy : ∀ S, y S ≠ ⊤) {S : V}
    (h0 : G.chargedPhiAtShares γ m y S ≠ 0) {b : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤)
    (t : ℝ≥0∞) (ht0 : t ≠ 0) (ht : t ≠ ⊤) :
    2 * b ≤ t * G.tangentConst γ m y S + t⁻¹ * (b ^ 2 * G.conductanceTerm γ m 0 S) := by
  have at' : G.chargedPhiAtShares γ m y S ≠ ⊤ := chargedPhiAtShares_ne_top hm hy S
  have hsum : ∑' p, m S p / G.prodCharge γ y p * G.chargedPhiAtShares γ m y S = 1 := by
    rw [ENNReal.tsum_mul_right, chargedPhiAtShares_apply]
    rw [chargedPhiAtShares_apply] at h0 at'
    exact ENNReal.mul_inv_cancel (ENNReal.inv_ne_top.mp at') (ENNReal.inv_ne_zero.mp h0)
  set a := G.chargedPhiAtShares γ m y S with ha
  have hb : b = ∑' p, m S p / G.prodCharge γ y p * a * b := by
    rw [ENNReal.tsum_mul_right, hsum, one_mul]
  nth_rw 1 [hb]
  rw [conductanceTerm_zero, tangentConst, chargePerNode_apply, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← ha]
  have g0 : G.prodCharge γ y p ≠ 0 := (prodCharge_pos y (hγ S p)).ne'
  have gt : G.prodCharge γ y p ≠ ⊤ := prodCharge_ne_top γ hy p
  have c0 : (γ S p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hγ S p).ne'
  have ct : (γ S p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set g := G.prodCharge γ y p
  set c := (γ S p : ℝ≥0∞)
  have hρ0 : a * c * g⁻¹ * b⁻¹ ≠ 0 := by
    simp [h0, c0, gt, hbt]
  have hρt : a * c * g⁻¹ * b⁻¹ ≠ ⊤ := by
    simp [at', ct, g0, hb0, ENNReal.mul_eq_top]
  refine ENNReal.two_mul_le_add_of_mul_le hρ0 hρt (le_of_eq ?_) (le_of_eq ?_) ht0 ht
  · calc m S p / g * a * b * (a * c * g⁻¹ * b⁻¹)
        = m S p * a ^ 2 * c * (g⁻¹) ^ 2 * (b * b⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = a ^ 2 * (m S p / g ^ 2) * c := by
          rw [ENNReal.mul_inv_cancel hb0 hbt, mul_one, div_eq_mul_inv, ENNReal.inv_pow]; ring
  · have h1 : a⁻¹ * c⁻¹ * g * b * (a * c * g⁻¹ * b⁻¹) = 1 := by
      calc a⁻¹ * c⁻¹ * g * b * (a * c * g⁻¹ * b⁻¹)
          = (a⁻¹ * a) * (c⁻¹ * c) * (g * g⁻¹) * (b * b⁻¹) := by ring
        _ = 1 := by
          rw [ENNReal.inv_mul_cancel h0 at', ENNReal.inv_mul_cancel c0 ct,
            ENNReal.mul_inv_cancel g0 gt, ENNReal.mul_inv_cancel hb0 hbt]
          ring
    rw [← ENNReal.eq_inv_of_mul_eq_one_left h1]
    calc m S p / g * a * b * (a⁻¹ * c⁻¹ * g * b)
        = m S p * b ^ 2 * c⁻¹ * (a * a⁻¹) * (g * g⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = b ^ 2 * (m S p / c) := by
          rw [ENNReal.mul_inv_cancel h0 at', ENNReal.mul_inv_cancel g0 gt, div_eq_mul_inv]; ring

/-- **One step of the tangent map at a finite vector against the conductance series.** For a vector
`z` finite at every rule, the tangent map at `z` applied to `S ↦ z(S)²·c_k(S)` is at most
`Φ_m(z)(R)²·c_{k+1}(R)`: the fractions `c_p(S)·z(S)/γ_z(p)` of the references of a production sum to
at most one, so the largest value is taken at the most conductive reference. Here `γ` is a positive
charge. -/
theorem tangentMap_smul_sq_mul_conductanceTerm_le (hγ : G.IsPositiveCharge γ) {z : V → ℝ≥0∞}
    (hz : ∀ S, z S ≠ ⊤) (k : ℕ) (R : V) :
    (G.tangentMap γ m z • fun S => z S ^ 2 * G.conductanceTerm γ m k S) R ≤
      G.chargedPhiAtShares γ m z R ^ 2 * G.conductanceTerm γ m (k + 1) R := by
  rw [NonnegKernel.smul_apply]
  set Φz := G.chargedPhiAtShares γ m z R
  calc ∑' S, G.tangentMap γ m z R S * (z S ^ 2 * G.conductanceTerm γ m k S)
      = ∑' p, Φz ^ 2 * (m R p / G.prodCharge γ z p ^ 2) *
          ∑' S, (G.mult R p S : ℝ≥0∞) * (z S ^ 2 * G.conductanceTerm γ m k S) := by
        simp only [tangentMap_apply]
        simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun p => tsum_congr fun S => ?_
        ring
    _ ≤ ∑' p, Φz ^ 2 * (m R p * ⨆ (S : V) (_ : G.mult R p S ≠ 0),
          G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        set g := G.prodCharge γ z p
        set μ := ⨆ (S : V) (_ : G.mult R p S ≠ 0),
          G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)
        have g0 : g ≠ 0 := (prodCharge_pos z (hγ R p)).ne'
        have gt : g ≠ ⊤ := prodCharge_ne_top γ hz p
        have hsumS : ∑' S, (G.mult R p S : ℝ≥0∞) * z S ≤ g := by
          simp only [g, prodCharge_eq_tsum]; exact le_add_self
        have hterm : ∀ S, (G.mult R p S : ℝ≥0∞) * (z S ^ 2 * G.conductanceTerm γ m k S) ≤
            (G.mult R p S : ℝ≥0∞) * z S * (g * μ) := by
          intro S
          rcases eq_or_ne (G.mult R p S) 0 with h0 | h0
          · simp [h0]
          have c0 : (G.mult R p S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr h0
          have ct : (G.mult R p S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have h1 : (G.mult R p S : ℝ≥0∞) * z S ≤ g := (ENNReal.le_tsum S).trans hsumS
          have h2 : G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞) ≤ μ :=
            le_iSup₂ (f := fun (S : V) (_ : G.mult R p S ≠ 0) =>
              G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)) S h0
          calc (G.mult R p S : ℝ≥0∞) * (z S ^ 2 * G.conductanceTerm γ m k S)
              = (G.mult R p S : ℝ≥0∞) * z S * ((G.mult R p S : ℝ≥0∞) * z S *
                  (G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞))) := by
                rw [div_eq_mul_inv]
                calc (G.mult R p S : ℝ≥0∞) * (z S ^ 2 * G.conductanceTerm γ m k S)
                    = (G.mult R p S : ℝ≥0∞) * z S * (z S * G.conductanceTerm γ m k S) *
                        ((G.mult R p S : ℝ≥0∞) * (G.mult R p S : ℝ≥0∞)⁻¹) := by
                      rw [ENNReal.mul_inv_cancel c0 ct]; ring
                  _ = _ := by ring
            _ ≤ (G.mult R p S : ℝ≥0∞) * z S * (g * μ) := by gcongr
        calc Φz ^ 2 * (m R p / g ^ 2) *
              ∑' S, (G.mult R p S : ℝ≥0∞) * (z S ^ 2 * G.conductanceTerm γ m k S)
            ≤ Φz ^ 2 * (m R p / g ^ 2) * ((∑' S, (G.mult R p S : ℝ≥0∞) * z S) * (g * μ)) := by
              rw [← ENNReal.tsum_mul_right]
              exact mul_le_mul_right (ENNReal.tsum_le_tsum hterm) _
          _ ≤ Φz ^ 2 * (m R p / g ^ 2) * (g * (g * μ)) := by gcongr
          _ = Φz ^ 2 * (m R p * μ) * (g ^ 2 * (g ^ 2)⁻¹) := by
              rw [div_eq_mul_inv]; ring
          _ = Φz ^ 2 * (m R p * μ) := by
              rw [ENNReal.mul_inv_cancel (pow_ne_zero 2 g0) (ENNReal.pow_ne_top gt), mul_one]
    _ = Φz ^ 2 * G.conductanceTerm γ m (k + 1) R := by
        rw [conductanceTerm_succ, ENNReal.tsum_mul_left]

/-- **One step of the bracket.** At unnormalised shares, for vectors `y ≤ z` finite at every rule
and a rule `R` where `Φ_m(y)(R)` and `Φ_m(z)(R)` are positive, the step bounds the difference
through the mean matrix of the row `p ↦ m_p·(Φ_m(y)(R)/γ_y(p))·(Φ_m(z)(R)/γ_z(p))`: `Φ_m(z)(R) −
Φ_m(y)(R) ≤ (M (z − y))(R)`. Here `γ` is a positive charge. -/
theorem chargedPhiAtShares_sub_le_meanMatrix_smul_sub (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y z : V → ℝ≥0∞} (hyz : y ≤ z) (hz : ∀ S, z S ≠ ⊤) {R : V}
    (hy0 : G.chargedPhiAtShares γ m y R ≠ 0) (hz0 : G.chargedPhiAtShares γ m z R ≠ 0) :
    G.chargedPhiAtShares γ m z R - G.chargedPhiAtShares γ m y R ≤
      (G.meanMatrix (fun R p => m R p *
        (G.chargedPhiAtShares γ m y R / G.prodCharge γ y p) *
        (G.chargedPhiAtShares γ m z R / G.prodCharge γ z p)) • (z - y)) R := by
  have hy : ∀ S, y S ≠ ⊤ := fun S => ne_top_of_le_ne_top (hz S) (hyz S)
  set a := G.chargedPhiAtShares γ m y R with ha
  set b := G.chargedPhiAtShares γ m z R with hb
  have at' : a ≠ ⊤ := chargedPhiAtShares_ne_top hm hy R
  have bt : b ≠ ⊤ := chargedPhiAtShares_ne_top hm hz R
  have hsa : (∑' p, m R p / G.prodCharge γ y p) * a = 1 := by
    rw [ha, chargedPhiAtShares_apply]
    rw [ha, chargedPhiAtShares_apply] at hy0 at'
    exact ENNReal.mul_inv_cancel (ENNReal.inv_ne_top.mp at') (ENNReal.inv_ne_zero.mp hy0)
  have hsb : (∑' p, m R p / G.prodCharge γ z p) * b = 1 := by
    rw [hb, chargedPhiAtShares_apply]
    rw [hb, chargedPhiAtShares_apply] at hz0 bt
    exact ENNReal.mul_inv_cancel (ENNReal.inv_ne_top.mp bt) (ENNReal.inv_ne_zero.mp hz0)
  set Q : ∀ R, G.Production R → ℝ≥0∞ := fun R p => m R p *
    (G.chargedPhiAtShares γ m y R / G.prodCharge γ y p) *
    (G.chargedPhiAtShares γ m z R / G.prodCharge γ z p) with hQ
  have hQa : ∑' p, Q R p * G.prodCharge γ y p = a := by
    calc ∑' p, Q R p * G.prodCharge γ y p
        = ∑' p, m R p / G.prodCharge γ z p * (a * b) := by
          refine tsum_congr fun p => ?_
          have g0 : G.prodCharge γ y p ≠ 0 := (prodCharge_pos y (hγ R p)).ne'
          have gt : G.prodCharge γ y p ≠ ⊤ := prodCharge_ne_top γ hy p
          simp only [hQ, ← ha, ← hb, div_eq_mul_inv]
          calc m R p * (a * (G.prodCharge γ y p)⁻¹) * (b * (G.prodCharge γ z p)⁻¹) *
                G.prodCharge γ y p
              = m R p * (G.prodCharge γ z p)⁻¹ * (a * b) *
                  ((G.prodCharge γ y p)⁻¹ * G.prodCharge γ y p) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel g0 gt, mul_one]
      _ = a := by
          rw [ENNReal.tsum_mul_right, mul_comm a b, ← mul_assoc, hsb, one_mul]
  have hQb : ∑' p, Q R p * G.prodCharge γ z p = b := by
    calc ∑' p, Q R p * G.prodCharge γ z p
        = ∑' p, m R p / G.prodCharge γ y p * (b * a) := by
          refine tsum_congr fun p => ?_
          have g0 : G.prodCharge γ z p ≠ 0 := (prodCharge_pos z (hγ R p)).ne'
          have gt : G.prodCharge γ z p ≠ ⊤ := prodCharge_ne_top γ hz p
          simp only [hQ, ← ha, ← hb, div_eq_mul_inv]
          calc m R p * (a * (G.prodCharge γ y p)⁻¹) * (b * (G.prodCharge γ z p)⁻¹) *
                G.prodCharge γ z p
              = m R p * (G.prodCharge γ y p)⁻¹ * (b * a) *
                  ((G.prodCharge γ z p)⁻¹ * G.prodCharge γ z p) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel g0 gt, mul_one]
      _ = b := by
          rw [ENNReal.tsum_mul_right, mul_comm b a, ← mul_assoc, hsa, one_mul]
  have hsplit : ∀ p : G.Production R, G.prodCharge γ z p =
      G.prodCharge γ y p + ∑' S, (G.mult R p S : ℝ≥0∞) * (z - y) S := by
    intro p
    rw [prodCharge_eq_tsum, prodCharge_eq_tsum, add_assoc, ← ENNReal.tsum_add]
    congr 1
    refine tsum_congr fun S => ?_
    rw [← mul_add, Pi.sub_apply, add_tsub_cancel_of_le (hyz S)]
  have key : b = a + (G.meanMatrix Q • (z - y)) R := by
    rw [← hQb, ← hQa]
    simp only [hsplit, mul_add, NonnegKernel.smul_apply, meanMatrix_apply]
    rw [ENNReal.tsum_add]
    congr 1
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun p => tsum_congr fun S => ?_
    ring
  rw [tsub_le_iff_left, ← key]

/-- **The Cauchy–Schwarz comparison along the bracket.** Under the positive rule floor, for a start
`v` finite at every rule and a base level `n`, let `W_0 = τ_{y_n}` and `W_{k+1} = J_{y_{n+1+k}}
W_k`, with `y_j = Φ_m^j(0)`, `τ_y` the tangent constant and `J_y` the tangent map at `y`. Then at
every `k`, every finite positive `t` and every rule, `2·(Φ_m^{n+1+k}(v) − y_{n+1+k}) ≤ t·W_k +
t⁻¹·Φ_m^{n+1+k}(v)²·c_k`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem two_mul_iterate_sub_iterate_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) {v : V → ℝ≥0∞}
    (hv : ∀ S, v S ≠ ⊤) (n : ℕ) (W : ℕ → V → ℝ≥0∞)
    (hW0 : W 0 = G.tangentConst γ m ((G.chargedPhiAtShares γ m)^[n] 0))
    (hWs : ∀ k, W (k + 1) =
      G.tangentMap γ m ((G.chargedPhiAtShares γ m)^[n + 1 + k] 0) • W k)
    (k : ℕ) {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ⊤) (R : V) :
    2 * ((G.chargedPhiAtShares γ m)^[n + 1 + k] v R -
        (G.chargedPhiAtShares γ m)^[n + 1 + k] 0 R) ≤
      t * W k R + t⁻¹ * ((G.chargedPhiAtShares γ m)^[n + 1 + k] v R ^ 2 *
        G.conductanceTerm γ m k R) := by
  set Φ := G.chargedPhiAtShares γ m with hΦ
  have h0fin : ∀ S, (0 : V → ℝ≥0∞) S ≠ ⊤ := fun S => ENNReal.zero_ne_top
  have hle : ∀ j, (⇑Φ)^[j] 0 ≤ (⇑Φ)^[j] v := fun j => Φ.monotone.iterate j fun S => by simp
  induction k generalizing t R with
  | zero =>
    rw [hW0, add_zero, Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc 2 * (Φ ((⇑Φ)^[n] v) R - Φ ((⇑Φ)^[n] 0) R) ≤ 2 * Φ ((⇑Φ)^[n] v) R := by
          gcongr; exact tsub_le_self
      _ ≤ _ := two_mul_le_tangentConst_add_sq_mul_conductanceTerm_zero hγ hm
          (iterate_chargedPhiAtShares_ne_top hm h0fin n)
          (chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF _ R).ne'
          (chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF _ R).ne'
          (chargedPhiAtShares_ne_top hm (iterate_chargedPhiAtShares_ne_top hm hv n) R) t ht0 ht
  | succ k ih =>
    have e : n + 1 + (k + 1) = n + 1 + k + 1 := by ring
    rw [hWs, e, Function.iterate_succ_apply', Function.iterate_succ_apply']
    set y := (⇑Φ)^[n + 1 + k] 0 with hy
    set z := (⇑Φ)^[n + 1 + k] v with hz
    have yt : ∀ S, y S ≠ ⊤ := iterate_chargedPhiAtShares_ne_top hm h0fin _
    have zt : ∀ S, z S ≠ ⊤ := iterate_chargedPhiAtShares_ne_top hm hv _
    have a0 : Φ y R ≠ 0 := (chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF y R).ne'
    have b0 : Φ z R ≠ 0 := (chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF z R).ne'
    have aT : Φ y R ≠ ⊤ := chargedPhiAtShares_ne_top hm yt R
    have bT : Φ z R ≠ ⊤ := chargedPhiAtShares_ne_top hm zt R
    set Q : ∀ R, G.Production R → ℝ≥0∞ := fun R p => m R p *
      (Φ y R / G.prodCharge γ y p) * (Φ z R / G.prodCharge γ z p) with hQ
    have hstep := chargedPhiAtShares_sub_le_meanMatrix_smul_sub hγ hm (hle (n + 1 + k)) zt a0 b0
    calc 2 * (Φ z R - Φ y R) ≤ 2 * (G.meanMatrix Q • (z - y)) R := by gcongr
      _ = ∑' S, ∑' p, Q R p * G.mult R p S * (2 * (z S - y S)) := by
          rw [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun S => ?_
          rw [meanMatrix_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun p => ?_
          rw [Pi.sub_apply]; ring
      _ ≤ ∑' S, ∑' p, (t * (Φ y R ^ 2 * (m R p / G.prodCharge γ y p ^ 2) * G.mult R p S *
            W k S) + t⁻¹ * (Φ z R ^ 2 * (m R p / G.prodCharge γ z p ^ 2) * G.mult R p S *
            (z S ^ 2 * G.conductanceTerm γ m k S))) := by
          refine ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun p => ?_
          have g0 : G.prodCharge γ y p ≠ 0 := (prodCharge_pos y (hγ R p)).ne'
          have gt : G.prodCharge γ y p ≠ ⊤ := prodCharge_ne_top γ yt p
          have h0 : G.prodCharge γ z p ≠ 0 := (prodCharge_pos z (hγ R p)).ne'
          have hT : G.prodCharge γ z p ≠ ⊤ := prodCharge_ne_top γ zt p
          set α := Φ y R / G.prodCharge γ y p with hα
          set β := Φ z R / G.prodCharge γ z p with hβ
          have α0 : α ≠ 0 := ENNReal.div_ne_zero.mpr ⟨a0, gt⟩
          have αt : α ≠ ⊤ := ENNReal.div_ne_top aT g0
          have β0 : β ≠ 0 := ENNReal.div_ne_zero.mpr ⟨b0, hT⟩
          have βt : β ≠ ⊤ := ENNReal.div_ne_top bT h0
          set ρ := α * β⁻¹ with hρ
          have ρ0 : ρ ≠ 0 := mul_ne_zero α0 (ENNReal.inv_ne_zero.mpr βt)
          have ρt : ρ ≠ ⊤ := ENNReal.mul_ne_top αt (ENNReal.inv_ne_top.mpr β0)
          have hs0 : t * ρ ≠ 0 := mul_ne_zero ht0 ρ0
          have hst : t * ρ ≠ ⊤ := ENNReal.mul_ne_top ht ρt
          have hinv : (t * ρ)⁻¹ = t⁻¹ * ρ⁻¹ := ENNReal.mul_inv (Or.inl ht0) (Or.inl ht)
          have hρinv : ρ⁻¹ = α⁻¹ * β := by
            rw [hρ, ENNReal.mul_inv (Or.inl α0) (Or.inl αt), inv_inv]
          have ea : Q R p * ρ = Φ y R ^ 2 * (m R p / G.prodCharge γ y p ^ 2) := by
            have : Φ y R ^ 2 * (m R p / G.prodCharge γ y p ^ 2) = m R p * α ^ 2 := by
              rw [hα]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
            rw [this]
            calc Q R p * ρ = m R p * α ^ 2 * (β * β⁻¹) := by
                  simp only [hQ, ← hα, ← hβ, hρ]; ring
              _ = m R p * α ^ 2 := by rw [ENNReal.mul_inv_cancel β0 βt, mul_one]
          have eb : Q R p * ρ⁻¹ = Φ z R ^ 2 * (m R p / G.prodCharge γ z p ^ 2) := by
            have : Φ z R ^ 2 * (m R p / G.prodCharge γ z p ^ 2) = m R p * β ^ 2 := by
              rw [hβ]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
            rw [this, hρinv]
            calc Q R p * (α⁻¹ * β) = m R p * β ^ 2 * (α * α⁻¹) := by
                  simp only [hQ, ← hα, ← hβ]; ring
              _ = m R p * β ^ 2 := by rw [ENNReal.mul_inv_cancel α0 αt, mul_one]
          have hih := ih hs0 hst S
          calc Q R p * G.mult R p S * (2 * (z S - y S))
              ≤ Q R p * G.mult R p S * (t * ρ * W k S +
                  (t * ρ)⁻¹ * (z S ^ 2 * G.conductanceTerm γ m k S)) := by gcongr
            _ = t * ((Q R p * ρ) * G.mult R p S * W k S) + t⁻¹ * ((Q R p * ρ⁻¹) *
                  G.mult R p S * (z S ^ 2 * G.conductanceTerm γ m k S)) := by
                rw [hinv]; ring
            _ = _ := by rw [ea, eb]
      _ = t * ∑' S, ∑' p, Φ y R ^ 2 * (m R p / G.prodCharge γ y p ^ 2) * G.mult R p S *
            W k S + t⁻¹ * ∑' S, ∑' p, Φ z R ^ 2 * (m R p / G.prodCharge γ z p ^ 2) *
            G.mult R p S * (z S ^ 2 * G.conductanceTerm γ m k S) := by
          simp_rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ = t * (G.tangentMap γ m y • W k) R + t⁻¹ * (G.tangentMap γ m z •
            fun S => z S ^ 2 * G.conductanceTerm γ m k S) R := by
          simp only [NonnegKernel.smul_apply, tangentMap_apply, ENNReal.tsum_mul_right]
          rfl
      _ ≤ t * (G.tangentMap γ m y • W k) R +
            t⁻¹ * (Φ z R ^ 2 * G.conductanceTerm γ m (k + 1) R) := by
          gcongr
          exact tangentMap_smul_sq_mul_conductanceTerm_le hγ zt k R

/-- **The tangent terms of the iterates from zero add up to at most the iterate.** At unnormalised
shares, with `y_j = Φ_m^j(0)`, `W_{n,0} = τ_{y_n}` and `W_{n,k+1} = J_{y_{n+1+k}} W_{n,k}`
(`τ_y` the tangent constant and `J_y` the tangent map at `y`): at every `N`,
`Σ_{k<N} W_{N−1−k,k} ≤ y_N`. -/
theorem sum_range_le_iterate_zero (hm : G.IsUnnormalizedShares m) (W : ℕ → ℕ → V → ℝ≥0∞)
    (hW0 : ∀ n, W n 0 = G.tangentConst γ m ((G.chargedPhiAtShares γ m)^[n] 0))
    (hWs : ∀ n k, W n (k + 1) =
      G.tangentMap γ m ((G.chargedPhiAtShares γ m)^[n + 1 + k] 0) • W n k)
    (N : ℕ) : ∑ k ∈ Finset.range N, W (N - 1 - k) k ≤ (G.chargedPhiAtShares γ m)^[N] 0 := by
  set Φ := G.chargedPhiAtShares γ m with hΦ
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∀ k ∈ Finset.range N, W (N + 1 - 1 - (k + 1)) (k + 1) =
        G.tangentMap γ m ((⇑Φ)^[N] 0) • W (N - 1 - k) k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have e1 : N + 1 - 1 - (k + 1) = N - 1 - k := by omega
      have e2 : N - 1 - k + 1 + k = N := by omega
      rw [e1, hWs, e2]
    have e0 : N + 1 - 1 - 0 = N := by omega
    rw [Finset.sum_range_succ', Finset.sum_congr rfl h1, ← Finset.smul_sum, e0, hW0,
      Function.iterate_succ_apply']
    intro R
    have hfin : ∀ S, (⇑Φ)^[N] 0 S ≠ ⊤ :=
      iterate_chargedPhiAtShares_ne_top hm (fun _ => ENNReal.zero_ne_top) N
    calc (G.tangentMap γ m ((⇑Φ)^[N] 0) • ∑ k ∈ Finset.range N, W (N - 1 - k) k +
          G.tangentConst γ m ((⇑Φ)^[N] 0)) R
        = (G.tangentMap γ m ((⇑Φ)^[N] 0) • ∑ k ∈ Finset.range N, W (N - 1 - k) k) R +
          G.tangentConst γ m ((⇑Φ)^[N] 0) R := rfl
      _ ≤ (G.tangentMap γ m ((⇑Φ)^[N] 0) • (⇑Φ)^[N] 0) R +
          G.tangentConst γ m ((⇑Φ)^[N] 0) R := by
          gcongr
          exact NonnegKernel.smul_mono_right _ ih R
      _ = Φ ((⇑Φ)^[N] 0) R := by
          rw [← tangentAffine_self_apply hm (chargedPhiAtShares_ne_top hm hfin R),
            tangentAffine_apply, add_comm]
          rfl

/-- **The bracket closes at the rate of the conductance series, from a finite start.** At a
positive charge, unnormalised shares and under the positive rule floor, for every start `v` finite
at every rule, every `N` and every rule `R`:
`(1 − Φ_m^N(0)(R)/Φ_m^N(v)(R))²·Σ_{k<N} 1/c_k(R) ≤ Φ_m^N(0)(R)`, with `c_k` the terms of the
conductance series. The inequality is exact in `[0, ∞]`. -/
theorem sq_one_sub_iterate_div_iterate_mul_sum_le_of_ne_top (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) {v : V → ℝ≥0∞}
    (hv : ∀ S, v S ≠ ⊤) (N : ℕ) (R : V) :
    (1 - (G.chargedPhiAtShares γ m)^[N] 0 R / (G.chargedPhiAtShares γ m)^[N] v R) ^ 2 *
        ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ ≤
      (G.chargedPhiAtShares γ m)^[N] 0 R := by
  set Φ := G.chargedPhiAtShares γ m with hΦ
  set W : ℕ → ℕ → V → ℝ≥0∞ := fun n k => Nat.rec (motive := fun _ => V → ℝ≥0∞)
    (G.tangentConst γ m ((⇑Φ)^[n] 0))
    (fun k w => G.tangentMap γ m ((⇑Φ)^[n + 1 + k] 0) • w) k with hW
  have hsum := sum_range_le_iterate_zero hm W (fun n => rfl) (fun n k => rfl) N R
  rw [Finset.sum_apply] at hsum
  refine le_trans ?_ hsum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have e : N - 1 - k + 1 + k = N := by omega
  set Y := (⇑Φ)^[N] 0 R with hY
  set Z := (⇑Φ)^[N] v R with hZ
  set E := W (N - 1 - k) k R with hE
  rcases eq_or_ne (G.conductanceTerm γ m k R) ⊤ with hct | hct
  · simp [hct]
  have hEY : E ≤ Y := by
    refine le_trans ?_ hsum
    exact Finset.single_le_sum (f := fun k => W (N - 1 - k) k R) (fun _ _ => by simp) hk
  have hYt : Y ≠ ⊤ := iterate_chargedPhiAtShares_ne_top hm (fun _ => ENNReal.zero_ne_top) N R
  have hEt : E ≠ ⊤ := ne_top_of_le_ne_top hYt hEY
  have Zt : Z ≠ ⊤ := iterate_chargedPhiAtShares_ne_top hm hv N R
  have Z0 : Z ≠ 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
    rw [hZ, Function.iterate_succ_apply']
    exact (chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF _ R).ne'
  have hCS : ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ →
      2 * (Z - Y) ≤ t * E + t⁻¹ * (Z ^ 2 * G.conductanceTerm γ m k R) := by
    intro t ht0 ht
    have h := two_mul_iterate_sub_iterate_le hγ hm hRF hv (N - 1 - k) (W (N - 1 - k)) rfl
      (fun k => rfl) k ht0 ht R
    rwa [e] at h
  have hB : Z ^ 2 * G.conductanceTerm γ m k R ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top Zt) hct
  have hA2 : (Z - Y) ^ 2 ≤ E * (Z ^ 2 * G.conductanceTerm γ m k R) :=
    ENNReal.sq_le_mul_of_forall_two_mul_le hEt hB hCS
  set η := 1 - Y / Z with hη
  have h1 : Z * η = Z - Y := by
    rw [hη, ENNReal.mul_sub (fun _ _ => Zt), mul_one, ENNReal.mul_div_cancel Z0 Zt]
  have h2 : Z ^ 2 * η ^ 2 ≤ Z ^ 2 * (E * G.conductanceTerm γ m k R) := by
    calc Z ^ 2 * η ^ 2 = (Z * η) ^ 2 := by ring
      _ = (Z - Y) ^ 2 := by rw [h1]
      _ ≤ E * (Z ^ 2 * G.conductanceTerm γ m k R) := hA2
      _ = Z ^ 2 * (E * G.conductanceTerm γ m k R) := by ring
  have h3 : η ^ 2 ≤ E * G.conductanceTerm γ m k R :=
    (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 Z0) (ENNReal.pow_ne_top Zt)).mp h2
  rcases eq_or_ne (G.conductanceTerm γ m k R) 0 with hc0 | hc0
  · rw [hc0, mul_zero, nonpos_iff_eq_zero] at h3
    simp [h3]
  · exact ENNReal.div_le_of_le_mul h3

/-- **The bracket closes at the rate of the conductance series.** At a positive charge,
unnormalised shares and under the positive rule floor, for EVERY start `v ∈ [0, ∞]^V` (the top
vector included), every `N` and every rule `R`:
`(1 − Φ_m^N(0)(R)/Φ_m^N(v)(R))²·Σ_{k<N} 1/c_k(R) ≤ Φ_m^N(0)(R)`, with `c_k` the terms of the
conductance series. The inequality is exact in `[0, ∞]`. -/
theorem sq_one_sub_iterate_div_iterate_mul_sum_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) (v : V → ℝ≥0∞)
    (N : ℕ) (R : V) :
    (1 - (G.chargedPhiAtShares γ m)^[N] 0 R / (G.chargedPhiAtShares γ m)^[N] v R) ^ 2 *
        ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ ≤
      (G.chargedPhiAtShares γ m)^[N] 0 R := by
  set Φ := G.chargedPhiAtShares γ m with hΦ
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  set u : ℕ → V → ℝ≥0∞ := fun j S => min (v S) j with hu
  have humono : Monotone u := fun i j hij S => min_le_min_left _ (Nat.cast_le.mpr hij)
  have husup : ⨆ j, u j = v := by
    funext S
    rw [iSup_apply, hu]
    simp only
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hit : ∀ n, (⇑Φ)^[n] (⨆ j, u j) = ⨆ j, (⇑Φ)^[n] (u j) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, chargedPhiAtShares_iSup hRF
        (fun i j hij => Φ.monotone.iterate n (humono hij))]
      congr 1
      funext j
      rw [Function.iterate_succ_apply']
  set Y := (⇑Φ)^[N] 0 R with hY
  set Zj : ℕ → ℝ≥0∞ := fun j => (⇑Φ)^[N] (u j) R with hZj
  have hZ : (⇑Φ)^[N] v R = ⨆ j, Zj j := by
    rw [← husup, hit, iSup_apply]
  have hZmono : Monotone Zj := fun i j hij => Φ.monotone.iterate N (humono hij) R
  have Y0 : Y ≠ 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
    rw [hY, Function.iterate_succ_apply']
    exact (chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF _ R).ne'
  have Yt : Y ≠ ⊤ := iterate_chargedPhiAtShares_ne_top hm (fun _ => ENNReal.zero_ne_top) N R
  set b : ℕ → ℝ≥0∞ := fun j => 1 - Y / Zj j with hb
  have hbmono : Monotone b := fun i j hij => by
    simp only [hb, div_eq_mul_inv]
    have h := ENNReal.inv_le_inv.mpr (hZmono hij)
    exact tsub_le_tsub_left (by gcongr) 1
  have hsup : 1 - Y / (⨆ j, Zj j) = ⨆ j, b j := by
    rw [div_eq_mul_inv, ENNReal.inv_iSup, ENNReal.mul_iInf_of_ne Y0 Yt, ENNReal.sub_iInf]
    rfl
  have hj : ∀ j, b j ^ 2 * ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ ≤ Y := fun j =>
    sq_one_sub_iterate_div_iterate_mul_sum_le_of_ne_top hγ hm hRF
      (fun S => ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _)) N R
  rw [hZ, hsup, sq, ENNReal.iSup_mul, ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup, ENNReal.iSup_mul]
  refine iSup_le fun j => ?_
  calc b i * b j * ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹
      ≤ b (max i j) * b (max i j) * ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ := by
        gcongr
        · exact hbmono (le_max_left i j)
        · exact hbmono (le_max_right i j)
    _ ≤ Y := by simpa [sq] using hj (max i j)

/-- **The bracket from zero and from the top, against the least fixed point.** At a positive
charge, unnormalised shares and under the positive rule floor, at every `N` and every rule `R`:
`(1 − Φ_m^N(0)(R)/Φ_m^N(∞)(R))²·Σ_{k<N} 1/c_k(R) ≤ Γ̄(R)`, with `Γ̄` the least fixed point and
`c_k` the terms of the conductance series. Both iterates are read off the presentation. -/
theorem sq_one_sub_iterate_div_iterate_top_mul_sum_le_chargedLfp (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) (N : ℕ) (R : V) :
    (1 - (G.chargedPhiAtShares γ m)^[N] 0 R / (G.chargedPhiAtShares γ m)^[N] ⊤ R) ^ 2 *
        ∑ k ∈ Finset.range N, (G.conductanceTerm γ m k R)⁻¹ ≤ G.chargedLfp γ m R := by
  refine (sq_one_sub_iterate_div_iterate_mul_sum_le hγ hm hRF ⊤ N R).trans ?_
  rw [chargedLfp_eq_iSup_iterate hRF, iSup_apply]
  exact le_iSup (fun n => (G.chargedPhiAtShares γ m)^[n] 0 R) N

end CountableSkeleton

end PricedGrammars
