/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.Analysis.ENNRealElementary
import PricedGrammars.Classical.NonnegKernel.DoobHarmonicCone
import PricedGrammars.Classical.NonnegKernel.ExcessiveIrreducible
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.PositiveChargeOutput
import PricedGrammars.Countable.SpineRootChoice
import PricedGrammars.Countable.StopEscapeSplit

/-!
# The direction of escape inside a profile, and the harmonic cone over a law

Let `x` be a solved charge of a closed share profile `sp`, `P = P_x` its pricing output,
`y = Γ̄^γ_P` the output's expected charge and `𝔥 = x − y` the harmonic part at `x`. The stop–escape
decomposition says: at every rule the profile is `y(R)/x(R)` times the exact read-off of `P` plus
the spine's escape probability `esc(R) = 𝔥(R)/x(R)` times the size-biased row
`P(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)`. It holds at any nonnegative function `γ` in place of the charge
(`CountableSkeleton.IsSolvedCharge.eq_stop_add_escape_of_any_charge`); at a positive charge it is
the decomposition of the slice point `Γ̄^γ_P + 𝔥` read from the profile's side. When `x` is the
least fixed point the exact read-off of `P` is the read-off of the priced law `rtr(sp)`.

On a productive skeleton under a charge floor, the fibre of the chart over a strictly positive law
`Q` of finite expected charge is the cone of finite nonnegative `M_Q`-harmonic functions
(`CountableSkeleton.harmonicPart_fibre_eq`). At a charge positive on every production and a law `Q`
of finite expected charge `y = Γ̄^γ_Q`, that cone is read three ways. Through the Doob transform
`M_Q^y R S = M_Q(R, S) y(S)/y(R)`, which loses the mass `d(R)/y(R) > 0` at every rule, has a finite
Green kernel and is irreducible iff `M_Q` is, `𝔥 ↦ 𝔥/y` maps the finite nonnegative harmonic cone of
`M_Q` bijectively onto that of `M_Q^y`. Over any countable decomposition `𝔥 = Σ_i 𝔥_i` into harmonic
functions, the shares at a rule are the probability that the spine stops times the exact read-off
plus `Σ_i (𝔥_i(R)/x(R))·Q^sb_{𝔥_i}(·|R)`. At an irreducible mean matrix and a harmonic `𝔥 ≢ 0`,
finite at `R`, a production of positive probability gets size-biased mass zero exactly when it is
terminal.

## Main results

* `CountableSkeleton.IsSolvedCharge.eq_stop_add_escape_of_any_charge` — a solved charge `x` of a
  closed share profile, at every `γ` (positivity is not asked): `sp_p = (1 − esc(R))·rd(P_x)_p +
  esc(R)·P_x(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)` at every rule and production.
* `CountableSkeleton.harmonicCone_doobTransform_expectedCharge` — positive charge, finite
  expected charge (any law, strict positivity not needed): the row-sum identity with positive
  loss, the finite Green kernel, irreducibility of `M_Q^y` iff of `M_Q`, and the cone bijection.
* `CountableSkeleton.lawFamily_eq_stop_add_tsum_escape` — positive charge, finite expected
  charge, a countable family of harmonic `𝔥_i` with finite sum at every rule: the barycentre at
  the family point `Γ̄^γ_Q + 𝔥`.
* `CountableSkeleton.IsSolvedCharge.eq_stop_add_tsum_escape` — a solved charge of a closed share
  profile, at every `γ` (positivity is not asked), a family of harmonic functions of the output's
  mean matrix summing to the harmonic part: the barycentre at `x`.
* `CountableSkeleton.sizeBiased_eq_zero_iff_isTerminal` — any row function with an irreducible
  mean matrix, a harmonic `𝔥 ≠ 0` finite at `R`, a production with `Q(p|R) ≠ 0`: size-biased mass
  zero iff terminal.
* `CountableSkeleton.IsSolvedCharge.sizeBiased_eq_zero_iff_isTerminal` — a solved charge of a
  share profile whose output has an irreducible mean matrix and whose harmonic part is not `0`.

## Modeling decisions

* **The exact read-off of the output.** The first component is `IsSolvedCharge.readOffPricedLaw`,
  the exact read-off of the law priced at `x`; at `x = Γ̄_sp` it is `readOffPricedLaw γ sp`
  by definition (`CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq`).
* **The size-biased row's properties are in `PricedGrammars.Countable.StopEscapeSplit`.** It is a
  probability row where `0 < 𝔥(R) < ∞` (`CountableSkeleton.tsum_sizeBiased_eq_one`), vanishes at
  every production all of whose references have `𝔥 = 0`, terminal productions included
  (`CountableSkeleton.sizeBiased_eq_zero_of_forall_mem_support`), and is the limit of the profiles
  along `Γ̄^γ_P + c·𝔥`, `c → ∞` (`CountableSkeleton.tendsto_lawFamily_expectedCharge_add_smul`).
* A countable decomposition is a family `𝔥 : ι → V → [0, ∞]` summed pointwise in `[0, ∞]`.
* "Transient" is read as a finite Green kernel at every pair of rules, "substochastic with
  positive loss" as the row-sum identity `Σ_S M_Q^y(R, S) + d(R)/y(R) = 1` with `d(R)/y(R) ≠ 0`.
* The cone isomorphism is division by `y`, pointwise, hence additive and positively
  homogeneous; it is stated as a bijection between the two finite harmonic cones with its
  inverse.

## Scope

* The minimal Martin boundary of `M_Q^y`, the Poisson–Martin integral representation of its
  harmonic cone, the escape law of the escaping spine and the barycentre over boundary points
  are not stated in this module (they are
  `CountableSkeleton.harmonicCone_martinRepresentation_doobTransform`,
  `CountableSkeleton.escapeLaw` and `CountableSkeleton.lawFamily_barycentre_minimalMartinBoundary`,
  with a rule reaching every rule); the barycentre here is over a countable decomposition chosen
  by the reader.
  The projection onto a finite core rule set is not treated here.
* The terminal-vanishing statements assume an irreducible mean matrix and `𝔥 ≢ 0`; nothing is
  claimed at a reducible kernel.

## Tags

countable skeleton, stop–escape decomposition, harmonic part, escape probability, size-biased row,
exact read-off, Doob transform, harmonic cone, barycentre
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **The stop–escape split of the shares at a solved charge, at any nonnegative function in place
of the charge**: at a solved charge `x` of a closed share profile `sp`, at every rule `R` and
production `p`, `sp(p|R) = (1 − esc(R))·rd(P_x)(p|R) + esc(R)·P_x(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)`, with
`rd(P_x)` the exact read-off of the pricing output and `𝔥` the harmonic part. Positivity is not
used. -/
theorem IsSolvedCharge.eq_stop_add_escape_of_any_charge (hx : G.IsSolvedCharge γ sp x)
    (hm : G.IsClosedShareProfile sp) (R : V) (p : G.Production R) :
    sp R p = (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
      G.escapeProbability γ sp x R * (G.pricingOutput γ sp x R p *
        (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ sp x S) /
          G.harmonicPart γ sp x R) := by
  have hsplit := hx.expectedCharge_add_harmonicPart hm
  have hxR0 : x R ≠ 0 := (hx.pos R).ne'
  have hxRt : x R ≠ ⊤ := hx.ne_top R
  have hyR : G.expectedCharge γ (G.pricingOutput γ sp x) R ≠ ⊤ :=
    ne_top_of_le_ne_top hxRt (le_self_add.trans_eq (congrFun hsplit R))
  have hhR : G.harmonicPart γ sp x R ≠ ⊤ := hx.harmonicPart_ne_top R
  have hread : hx.readOffPricedLaw R p = G.pricingOutput γ sp x R p *
      G.prodCharge γ (G.expectedCharge γ (G.pricingOutput γ sp x)) p /
        G.expectedCharge γ (G.pricingOutput γ sp x) R := by
    rw [IsSolvedCharge.readOffPricedLaw, chartInv_apply, IsSolvedCharge.pricedLaw_productionLaw,
      hx.pricedLaw_rows, prodChargeAtExpected_apply]
  have hstop : 1 - G.escapeProbability γ sp x R =
      G.expectedCharge γ (G.pricingOutput γ sp x) R / x R := by
    rw [escapeProbability_apply]
    refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top hhR hxR0) ?_
    rw [← ENNReal.add_div, ← Pi.add_apply, hsplit, ENNReal.div_self hxR0 hxRt]
  have hley : G.pricingOutput γ sp x R p *
      G.prodCharge γ (G.expectedCharge γ (G.pricingOutput γ sp x)) p ≤
        G.expectedCharge γ (G.pricingOutput γ sp x) R := by
    have h := (ENNReal.le_tsum p).trans_eq
      (tsum_pricingOutput_mul_prodChargeAtExpected_div (G := G) (γ := γ) (m := sp) (x := x) R)
    rw [prodChargeAtExpected_apply] at h
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.2 hxRt)
      (ENNReal.inv_ne_top.2 hxR0)).1 (by simpa only [div_eq_mul_inv] using h)
  have hleh : G.pricingOutput γ sp x R p *
      (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ sp x S) ≤
        G.harmonicPart γ sp x R :=
    (ENNReal.le_tsum p).trans_eq
      (tsum_mul_sum_mult_eq_of_isHarmonic (hx.isHarmonic_harmonicPart hm) R)
  rw [hstop, hread, ENNReal.div_mul_div_cancel_of_le_of_ne_top hley hyR, escapeProbability_apply,
    ENNReal.div_mul_div_cancel_of_le_of_ne_top hleh hhR, ← ENNReal.add_div, ← mul_add,
    ← prodCharge_add, hsplit, pricingOutput_apply]
  by_cases h0 : G.prodCharge γ x p = 0
  · have hsp : sp R p = 0 := by
      by_contra hne
      have hfix := congrFun hx.fixed R
      rw [chargedPhiAtShares_apply] at hfix
      have htop : ∑' q, sp R q / G.prodCharge γ x q = ⊤ :=
        top_unique ((ENNReal.div_zero hne).symm.trans_le
          (ENNReal.le_tsum (f := fun q => sp R q / G.prodCharge γ x q) p |>.trans_eq'
            (by rw [h0])))
      rw [htop, ENNReal.inv_top] at hfix
      exact hxR0 hfix.symm
    rw [hsp, zero_mul, ENNReal.zero_div, zero_mul, ENNReal.zero_div]
  · rw [ENNReal.div_mul_cancel h0 (prodCharge_ne_top γ hx.ne_top p),
      ENNReal.mul_div_cancel_right hxR0 hxRt]

/-- **The harmonic cone through the Doob transform by the expected charge.** At a charge positive
on every production and a law `Q` of finite expected charge `y = Γ̄^γ_Q`, the transform
`M_Q^y R S = M_Q(R, S) y(S)/y(R)` loses the positive mass `d(R)/y(R)` at every rule, has a finite
Green kernel, is irreducible iff `M_Q` is, and `𝔥 ↦ 𝔥/y` is a bijection from the finite
nonnegative `M_Q`-harmonic functions onto the finite nonnegative `M_Q^y`-harmonic functions with
inverse `g ↦ g·y`. -/
theorem harmonicCone_doobTransform_expectedCharge (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows) :
    (∀ R, ∑' S, (G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows) R S +
        G.chargePerNode γ Q.rows R / G.expectedCharge γ Q.rows R = 1) ∧
      (∀ R, G.chargePerNode γ Q.rows R / G.expectedCharge γ Q.rows R ≠ 0) ∧
      (∀ R S, ((G.meanMatrix Q.rows).doobTransform
        (G.expectedCharge γ Q.rows)).green R S ≠ ⊤) ∧
      (((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows)).IsIrreducible ↔
        (G.meanMatrix Q.rows).IsIrreducible) ∧
      Set.BijOn (fun 𝔥 R => 𝔥 R / G.expectedCharge γ Q.rows R)
        {𝔥 | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤}
        {g | ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows)).IsHarmonic g ∧
          ∀ R, g R ≠ ⊤} ∧
      Set.InvOn (fun g R => g R * G.expectedCharge γ Q.rows R)
        (fun 𝔥 R => 𝔥 R / G.expectedCharge γ Q.rows R)
        {𝔥 | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤}
        {g | ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows)).IsHarmonic g ∧
          ∀ R, g R ≠ ⊤} := by
  have hpos : ∀ R, G.expectedCharge γ Q.rows R ≠ 0 := fun R =>
    (expectedCharge_pos hγ Q R).ne'
  have hgreen : ∀ R S, (G.meanMatrix Q.rows).green R S ≠ ⊤ := by
    intro R S htop
    have h := treeLawVisitation_mul_chargePerNode_le_expectedCharge γ Q.rows R S
    rw [htop, ENNReal.top_mul (chargePerNode_pos hγ Q S).ne'] at h
    exact hQ R (top_le_iff.mp h)
  obtain ⟨hbij, hinv⟩ := NonnegKernel.bijOn_div_isHarmonic_doobTransform
    (K := G.meanMatrix Q.rows) hpos hQ
  exact ⟨fun R => NonnegKernel.tsum_doobTransform_add_div (expectedCharge_eq γ Q.rows)
      (hpos R) (hQ R),
    fun R => (ENNReal.div_pos (chargePerNode_pos hγ Q R).ne' (hQ R)).ne',
    fun R S => (NonnegKernel.green_doobTransform_ne_top_iff hpos hQ R S).mpr (hgreen R S),
    NonnegKernel.isIrreducible_doobTransform_iff hpos hQ, hbij, hinv⟩

/-- **The shares are a barycentre over any countable decomposition of the harmonic part**, at the
family point. At a charge positive on every production, a law `Q` of finite expected charge and
harmonic `𝔥_i` (`i : ι`, countable or not) with `𝔥 = Σ_i 𝔥_i` finite at every rule, the family of
`Q` at `x = Γ̄^γ_Q + 𝔥` is, at every rule, `1 − esc(R)` times the exact read-off of `Q` plus
`Σ_i (𝔥_i(R)/x(R))·Q^sb_{𝔥_i}(·|R)`; the coefficients `𝔥_i(R)/x(R)` add up to `esc(R)`; under a
charge floor the first term carries the read-off of the priced law. -/
theorem lawFamily_eq_stop_add_tsum_escape (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) {ι : Type*} (𝔥 : ι → V → ℝ≥0∞)
    (hh : ∀ i, (G.meanMatrix Q.rows).IsHarmonic (𝔥 i)) (hfin : ∀ R, ∑' i, 𝔥 i R ≠ ⊤) :
    (∀ R, G.escapeProbability γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S))
        (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R =
      ∑' i, 𝔥 i R / (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R) ∧
    (∀ R (p : G.Production R),
      G.lawFamily γ Q (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R p =
        (1 - G.escapeProbability γ
            (G.lawFamily γ Q (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S))
            (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R) * G.chartInv γ Q R p +
          ∑' i, 𝔥 i R / (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R *
            (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) /
              𝔥 i R)) ∧
    (G.HasChargeFloor γ → ∀ R (p : G.Production R),
      G.lawFamily γ Q (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R p =
        (1 - G.escapeProbability γ
            (G.lawFamily γ Q (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S))
            (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R) *
          G.readOffPricedLaw γ
            (G.lawFamily γ Q (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S)) R p +
          ∑' i, 𝔥 i R / (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R *
            (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) /
              𝔥 i R)) := by
  have hH := NonnegKernel.isHarmonic_tsum 𝔥 hh
  have hesc := escapeProbability_lawFamily_expectedCharge_add hγ hΓ hH hfin
  have hsum : ∀ R, ∑' i, 𝔥 i R / (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R =
      (∑' i, 𝔥 i R) / (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R := fun R => by
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  have hterm : ∀ R (p : G.Production R),
      G.escapeProbability γ
          (G.lawFamily γ Q (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S))
          (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R *
        (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * ∑' i, 𝔥 i S) /
          ∑' i, 𝔥 i R) =
      ∑' i, 𝔥 i R / (G.expectedCharge γ Q.rows + fun S => ∑' i, 𝔥 i S) R *
        (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) /
          𝔥 i R) := fun R p => by
    rw [hesc R, sizeBiased_tsum_eq 𝔥 hh (hfin R) p]
    exact ENNReal.tsum_div_mul_tsum_div_mul (fun i => 𝔥 i R) _ _ (hfin R)
  refine ⟨fun R => (hesc R).trans (hsum R).symm, fun R p => ?_, fun hfl R p => ?_⟩
  · rw [lawFamily_eq_stop_add_escape hγ hΓ hH hfin R p, hterm R p]
  · rw [lawFamily_eq_stop_add_escape_of_hasChargeFloor hfl hΓ hH hfin R p, hterm R p]

/-- **The shares are a barycentre over any countable decomposition of the harmonic part**, at a
solved charge. At a solved charge `x` of a closed share profile `sp` with output `P` and harmonic
part `𝔥`, at any nonnegative function `γ` in place of the charge, and harmonic functions `𝔥_i` of
`M_P` with `Σ_i 𝔥_i = 𝔥`, the shares at every rule are `1 − esc(R)` times the exact read-off at `x`
plus `Σ_i (𝔥_i(R)/x(R))·P^sb_{𝔥_i}(·|R)`, and the coefficients `𝔥_i(R)/x(R)` add up to `esc(R)`.
Positivity is not used. -/
theorem IsSolvedCharge.eq_stop_add_tsum_escape
    {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsClosedShareProfile sp) {ι : Type*} (𝔥 : ι → V → ℝ≥0∞)
    (hh : ∀ i, (G.meanMatrix (G.pricingOutput γ sp x)).IsHarmonic (𝔥 i))
    (hsum : ∀ R, ∑' i, 𝔥 i R = G.harmonicPart γ sp x R) :
    (∀ R, G.escapeProbability γ sp x R = ∑' i, 𝔥 i R / x R) ∧
    ∀ R (p : G.Production R), sp R p =
      (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
        ∑' i, 𝔥 i R / x R *
          (G.pricingOutput γ sp x R p *
            (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) / 𝔥 i R) := by
  have hfin : ∀ R, ∑' i, 𝔥 i R ≠ ⊤ := fun R => (hsum R).symm ▸ hx.harmonicPart_ne_top R
  have hesc : ∀ R, G.escapeProbability γ sp x R = (∑' i, 𝔥 i R) / x R := fun R => by
    rw [escapeProbability, hsum R]
  refine ⟨fun R => by rw [hesc R]; simp only [div_eq_mul_inv, ENNReal.tsum_mul_right],
    fun R p => ?_⟩
  have hpart : G.harmonicPart γ sp x = fun S => ∑' i, 𝔥 i S := funext fun S => (hsum S).symm
  rw [hx.eq_stop_add_escape_of_any_charge hsp R p, hpart, hesc R,
    sizeBiased_tsum_eq 𝔥 hh (hfin R) p,
    ENNReal.tsum_div_mul_tsum_div_mul (fun i => 𝔥 i R) _ _ (hfin R)]

/-- **At an irreducible mean matrix the size-biased row vanishes exactly at the terminal
productions.** For a row function `Q` whose mean matrix is irreducible, a harmonic `𝔥 ≠ 0` finite
at `R`, and a production `p` of `R` with `Q(p|R) ≠ 0`, `Q^sb_𝔥(p|R) = 0` iff `p` is terminal. -/
theorem sizeBiased_eq_zero_iff_isTerminal {Q : ∀ R, G.Production R → ℝ≥0∞} {𝔥 : V → ℝ≥0∞}
    (hirr : (G.meanMatrix Q).IsIrreducible) (hh : (G.meanMatrix Q).IsHarmonic 𝔥) (hne : 𝔥 ≠ 0)
    {R : V} (hR : 𝔥 R ≠ ⊤) (p : G.Production R) (hQ : Q R p ≠ 0) :
    Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R = 0 ↔
      G.IsTerminal p := by
  have hpos : ∀ S, 𝔥 S ≠ 0 := fun S h0 => hne (hirr.eq_zero_of_isExcessive hh.isExcessive h0)
  rw [ENNReal.div_eq_zero_iff, or_iff_left hR, mul_eq_zero, or_iff_right hQ,
    Finset.sum_eq_zero_iff, IsTerminal, ← Finsupp.support_eq_empty]
  constructor
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
    have h1 := h S hS
    rw [mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact Finsupp.mem_support_iff.mp hS (by exact_mod_cast h1)
    · exact hpos S h1
  · intro h S hS
    rw [h] at hS
    exact absurd hS (Finset.notMem_empty S)

/-- **At a solved charge of a share profile, with an irreducible mean matrix of the output and a
nonzero harmonic part, the size-biased row vanishes exactly at the terminal productions.** -/
theorem IsSolvedCharge.sizeBiased_eq_zero_iff_isTerminal {sp : ∀ R, G.Production R → ℝ≥0∞}
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    (hirr : (G.meanMatrix (G.pricingOutput γ sp x)).IsIrreducible)
    (hne : G.harmonicPart γ sp x ≠ 0) (R : V) (p : G.Production R) :
    G.pricingOutput γ sp x R p *
        (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ sp x S) /
          G.harmonicPart γ sp x R = 0 ↔ G.IsTerminal p :=
  CountableSkeleton.sizeBiased_eq_zero_iff_isTerminal hirr
    (hx.isHarmonic_harmonicPart hsp.isClosedShareProfile) hne (hx.harmonicPart_ne_top R) p
    (pricingOutput_pos (hsp.1 R p).1 (hx.pos R) hx.ne_top).ne'


end CountableSkeleton

end PricedGrammars

end
