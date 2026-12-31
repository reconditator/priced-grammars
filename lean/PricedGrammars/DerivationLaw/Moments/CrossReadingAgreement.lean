/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Moments.CrossReading
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Divergence.RowKL
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.DerivationLaw.Visitation.TreeLawVisitationSupport
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeResolvent
import PricedGrammars.Pricing.PricedOutputCharacterization
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Skeleton.ChargedDerivation
import PricedGrammars.Skeleton.RuleDivergence

/-!
# Reading one law at a second charge: one solve, one share vector, and the agreement residual

Let `Q` be drawn rows (`Skeleton.IsDrawnRows`: the output of a priced grammar, or the rows
a cut pricing draws) and `B` a second charge positive on every production. Read at `B`, the
law `Q` has an expected `B`-charge `Γ̄^B_Q`, production charges `Γ̄^B_Q(·)` at
`Γ̄^B_Q` and the shares the chart reads off at `B`, `m = chartInv B Q`. This file proves what
that reading is:

* at the output `Q` of a priced grammar on a productive skeleton, `Γ̄^B_Q = (I − M_Q)^{-1}·d^B_Q`,
  with `I − M_Q` invertible, and `Γ̄^B_Q` is the mean of the accumulated `B`-charge of a derivation
  drawn from `Q`;
* there, `m` is the unique share vector whose pricing at `B` outputs `Q`, and the pricing at
  `(B, m)` has solved charge `Γ̄^B_Q`, equal to the expected charge of the law, and solved charge
  `Γ̄^B_Q(·)` through productions — one solve, one share vector;
* on a productive skeleton, `m ≡ 1` exactly when `Q` is the equal-share pricing at `B` (the
  agreement criterion);
* rescaling the first charge changes no pricing output, rescaling `B` scales `Γ̄^B_Q` and
  `Γ̄^B_Q(·)` and leaves `m`, the work distribution and the residuals fixed;
* the work distribution `m|_R/n_R` is a probability row, the agreement residual is the
  divergence `KL(m|_R/n_R ‖ uniform)`, nonnegative, zero exactly when the shares at `R` are equal,
  and its visit-weighted total from a start vanishes exactly when `m ≡ 1` on the reach of the start;
* on a productive skeleton, at an equal-share pricing at the changed charge `γ·e^h`, read at `γ`,
  the cross shares are the change of chart `Γ̄^γ_Q(p)·Γ̄(R)/(Γ̄^γ_Q(R)·Γ̄(p))`, the residual from
  `s` vanishes exactly when that law is the equal-share law at `γ` on the reach of `s`, and some
  nonzero exponent leaves that law in place.

## Main results

* `CrossAgreement.cross_reading_output` — one solve, one share vector, at a priced output.
* `CrossAgreement.cross_agreement_criterion` — the agreement criterion.
* `CrossAgreement.cross_reading_rescale` — the effect of rescaling either charge.
* `CrossAgreement.workShare_nonneg`, `CrossAgreement.sum_workShare`,
  `CrossAgreement.agreementResidual_eq_rowKL`, `CrossAgreement.agreementResidual_nonneg`,
  `CrossAgreement.agreementResidual_eq_zero_iff`, `CrossAgreement.agreementResidualFrom_eq_zero_iff`
  — the work distribution and the residuals.
* `CrossAgreement.cross_changed_charge_reading` — the reading at a changed charge.

## Modeling decisions

* **Measurement only.** Every statement reads a given law `Q` at a given charge; no law is formed,
  mixed or edited. The priced laws enter through `Skeleton.IsDrawnRows` (or, for
  `CrossAgreement.cross_reading_output` and `CrossAgreement.cross_changed_charge_reading`, a
  `PricedGrammar`); the proofs use only that such rows are proper, strictly positive and
  subcritical, but apart from `CrossAgreement.cross_reading_rescale`, which holds at every row
  assignment, no reading is stated for bare rows with those three properties.
* **Inverse and junk values.** `(I − M_Q)^{-1}` is Mathlib's matrix inverse, stated together with
  the invertibility of `I − M_Q`, so the formula is never read at the junk inverse.
* **Uniform row.** The uniform row of a rule is written `fun T _ => (n_T)⁻¹`, the
  `RuleDivergence.uniformRow` unfolded.

## Scope

Everything is stated on a skeleton; `CrossAgreement.cross_reading_output`,
`CrossAgreement.cross_agreement_criterion` and `CrossAgreement.cross_changed_charge_reading` assume
that every rule derives a finite derivation. The reading at a changed charge exhibits one nonzero
exponent leaving the equal-share law in place; it does not describe the whole cone of charges
pricing one law.

## Tags

cross-reading, reading off by the chart, agreement criterion, agreement residual, work distribution,
charge rescale, change of charge
-/

@[expose] public section

open scoped BigOperators

open MeasureTheory Matrix

namespace PricedGrammars

namespace CrossAgreement

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### One solve, one share vector -/

/-- **One solve, one share vector.** On a productive skeleton, at the output `Q` of a
priced grammar and a second charge `B` positive on every production: `I − M_Q` is invertible and
`Γ̄^B_Q = (I − M_Q)^{-1}·d^B_Q`; `Γ̄^B_Q` is the mean accumulated `B`-charge under `Q`; exactly one
share vector prices `Q` at `B`, namely `chartInv B Q`, and the pricing at `(B, chartInv B Q)` has
solved charge `Γ̄^B_Q`, equal to the expected charge of the law, and solved charge `Γ̄^B_Q(·)`
through productions. -/
theorem cross_reading_output (hprod : G.Productive) (P : G.PricedGrammar)
    (B : G.ProdFun) (hB : G.IsPositiveCharge B) :
    IsUnit (1 - G.meanMatrix P.output) ∧
    G.expectedCharge B P.output = (1 - G.meanMatrix P.output)⁻¹ *ᵥ G.chargePerNode B P.output ∧
    (∀ R : V, Integrable (fun τ : G.Derivation R => τ.pathStat B) (P.derivationMeasure R) ∧
      P.statMean B R = G.expectedCharge B P.output R) ∧
    (∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart B m = P.output) ∧
    G.IsShareVector (G.chartInv B P.output) ∧
    G.chart B (G.chartInv B P.output) = P.output ∧
    G.chargedLfp B (G.chartInv B P.output) = G.expectedCharge B P.output ∧
    G.prodChargeFun B (G.chargedLfp B (G.chartInv B P.output))
        = G.prodChargeAtExpected B P.output := by
  have hsub := P.isSubcriticalLaw_output
  have hdrawn : Skeleton.IsDrawnRows G P.output := Or.inl ⟨P, rfl⟩
  have hQ := Skeleton.isProperLaw_of_isDrawnRows hdrawn
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hdrawn
  have hshare := ChargedChartBijection.isShareVector_chartInv hB hQ hpos hsub
  have hchart := ChargedChartBijection.chart_chartInv hB hQ hpos hsub
  have hW := chargedLfp_chartInv hprod hB hQ hpos hsub
  refine ⟨G.isUnit_one_sub_meanMatrix hsub, expectedCharge_eq_inv_one_sub_mulVec hsub B,
    fun R => ⟨P.integrable_pathStat B R,
        statMean_eq_expectedCharge P B R⟩,
    ⟨G.chartInv B P.output, ⟨hshare, hchart⟩, fun m hm =>
      ImportedLaw.eq_chartInv_of_chart_eq hprod hB hm.1 hm.2⟩,
    hshare, hchart, hW, ?_⟩
  rw [hW]
  rfl

/-! ### The agreement criterion -/

/-- **The agreement criterion.** On a productive skeleton, at drawn rows `Q`
and charges `A`, `B` positive on every production: the shares reading `Q` at `B` are equal
exactly when `Q` is the equal-share pricing at `B`; and when `Q` is the equal-share pricing at `A`,
this happens exactly when the equal-share pricings at `A` and `B` coincide, which in turn happens
exactly when the equal-share pricing at `B`, read at `A`, has equal shares. -/
theorem cross_agreement_criterion (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {A B : G.ProdFun} (hA : G.IsPositiveCharge A)
    (hB : G.IsPositiveCharge B) :
    (G.chartInv B Q = G.equalShares ↔ Q = G.chart B G.equalShares) ∧
    (Q = G.chart A G.equalShares →
      (G.chartInv B Q = G.equalShares ↔ G.chart A G.equalShares = G.chart B G.equalShares) ∧
      (G.chart A G.equalShares = G.chart B G.equalShares ↔
        G.chartInv A (G.chart B G.equalShares) = G.equalShares)) := by
  have h1 : G.chartInv B Q = G.equalShares ↔ Q = G.chart B G.equalShares :=
    (ImportedLaw.chartInv_eq_equalShares_iff hB
      (Skeleton.isProperLaw_of_isDrawnRows hQ)
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)).trans eq_comm
  refine ⟨h1, fun hQA => ⟨hQA ▸ h1, ?_⟩⟩
  obtain ⟨hp, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hprod hB (isShareVector_equalShares (G := G))
  exact (ImportedLaw.chartInv_eq_equalShares_iff hA hp hpos hsub).symm

/-! ### Rescaling the charges -/

/-- **Rescaling the charges.** Rescaling the first charge `A` by `c > 0` changes no pricing
output; rescaling the reading charge `B` by `c` scales `Γ̄^B_Q` and `Γ̄^B_Q(·)` by `c` and leaves
the read shares, the work distribution and both agreement residuals unchanged. -/
theorem cross_reading_rescale (Q A B : G.ProdFun) {c : ℝ} (hc : 0 < c) :
    (∀ m : G.ProdFun,
      G.chart (fun R p => c * A R p) m = G.chart A m) ∧
    G.expectedCharge (fun R p => c * B R p) Q = c • G.expectedCharge B Q ∧
    G.prodChargeAtExpected (fun R p => c * B R p) Q = (fun R p =>
        c * G.prodChargeAtExpected B Q R p) ∧
    G.chartInv (fun R p => c * B R p) Q = G.chartInv B Q ∧
    G.workShare (fun R p => c * B R p) Q = G.workShare B Q ∧
    G.agreementResidual (fun R p => c * B R p) Q = G.agreementResidual B Q ∧
    G.agreementResidualFrom (fun R p => c * B R p) Q = G.agreementResidualFrom B Q :=
  ⟨fun m => ChargeRescale.chart_smul G A m hc, ChargeRescale.expectedCharge_smul G B Q c,
    ChargeRescale.prodChargeAtExpected_smul G B Q c, ChargeRescale.chartInv_smul G B Q hc.ne',
    workShare_const_mul B Q hc.ne', agreementResidual_const_mul B Q hc.ne',
    agreementResidualFrom_const_mul B Q hc.ne'⟩

/-! ### The work distribution and the agreement residual -/

omit [DecidableEq V] in
/-- **Equal shares at a rule are unit shares**: at a share vector, if all the shares at a rule are
equal, each of them is `1`. -/
theorem eq_one_of_forall_eq {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (heq : ∀ p q : G.Production R, m R p = m R q) (p : G.Production R) : m R p
        = 1 := by
  have hsum := hm.2 R
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hconst : ∑ q : G.Production R, m R q = (G.n R : ℝ) * m R p := by
    rw [Finset.sum_congr rfl fun q _ => heq q p, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rfl
  rw [hconst] at hsum
  exact (mul_right_eq_self₀.1 hsum).resolve_right hn

/-- **The work distribution is nonnegative.** On a skeleton, at priced rows
and a charge positive on every production, the work distribution `θ = workShare B Q` is
nonnegative. -/
theorem workShare_nonneg {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {B : G.ProdFun} (hB : G.IsPositiveCharge B) (R : V)
    (p : G.Production R) : 0 ≤ G.workShare B Q R p := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hm := ChargedChartBijection.isShareVector_chartInv hB hQp hpos hsub
  rw [workShare_apply]
  exact div_nonneg (hm.1 R p).le (Nat.cast_nonneg _)

/-- **The work distribution sums to one** at every rule, on a skeleton, at drawn
rows and a charge positive on every production. -/
theorem sum_workShare {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {B : G.ProdFun} (hB : G.IsPositiveCharge B)
    (R : V) : ∑ p : G.Production R, G.workShare B Q R p = 1 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hm := ChargedChartBijection.isShareVector_chartInv hB hQp hpos hsub
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  simp only [workShare_apply]
  rw [← Finset.sum_div, hm.2 R, div_self hn]

/-- **The agreement residual is a divergence from the uniform row**: on a skeleton, at
priced rows and a charge positive on every production, the agreement residual of a rule
is `KL(θ_R ‖ uniform)`. -/
theorem agreementResidual_eq_rowKL {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {B : G.ProdFun} (hB : G.IsPositiveCharge B) (R : V) :
    G.agreementResidual B Q R =
      VisitKL.rowKL G (G.workShare B Q) (fun T _ => ((G.n T : ℝ))⁻¹) R :=
  (rowKL_uniform_eq (sum_workShare hQ hB R)).symm

/-- **The agreement residual is nonnegative**, on a skeleton, at drawn rows
and a charge positive on every production. -/
theorem agreementResidual_nonneg {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {B : G.ProdFun} (hB : G.IsPositiveCharge B)
    (R : V) : 0 ≤ G.agreementResidual B Q R := by
  have hU : G.IsProperLaw (fun T (_ : G.Production T) => ((G.n T : ℝ))⁻¹) :=
    ⟨fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _),
      fun _ => RuleDivergence.sum_uniformRow⟩
  have hUpos : G.IsPositiveLaw (fun T (_ : G.Production T) => ((G.n T : ℝ))⁻¹) := fun T p =>
    inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩))
  have hθ : G.IsProperLaw (G.workShare B Q) :=
    ⟨workShare_nonneg hQ hB, fun R => sum_workShare hQ hB R⟩
  exact (agreementResidual_eq_rowKL hQ hB R).symm ▸
    DivergenceRigidity.rowKL_nonneg hθ hU hUpos R

/-- The agreement residual of a rule vanishes exactly when the read shares at it are all `1`, on a
skeleton, at priced rows and a charge positive on every production. -/
theorem agreementResidual_eq_zero_iff_chartInv_eq_one {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {B : G.ProdFun} (hB : G.IsPositiveCharge B) (R : V) :
    G.agreementResidual B Q R = 0 ↔ ∀ p : G.Production R, G.chartInv B Q R p = 1 := by
  have hU : G.IsProperLaw (fun T (_ : G.Production T) => ((G.n T : ℝ))⁻¹) :=
    ⟨fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _),
      fun _ => RuleDivergence.sum_uniformRow⟩
  have hUpos : G.IsPositiveLaw (fun T (_ : G.Production T) => ((G.n T : ℝ))⁻¹) := fun T p =>
    inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩))
  have hθ : G.IsProperLaw (G.workShare B Q) :=
    ⟨workShare_nonneg hQ hB, fun R => sum_workShare hQ hB R⟩
  have hKL := agreementResidual_eq_rowKL hQ hB
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  constructor
  · intro h p
    have h' := DivergenceRigidity.eq_of_rowKL_eq_zero hθ hU hUpos ((hKL R).symm.trans h) p
    rw [workShare_apply, div_eq_iff hn, inv_mul_cancel₀ hn] at h'
    exact h'
  · intro h
    rw [hKL R, VisitKL.rowKL]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [workShare_apply, h p, one_div, div_self (inv_ne_zero hn), Real.log_one, mul_zero]

/-- **The agreement residual vanishes exactly at equal read shares**, on a skeleton,
at priced rows and a charge positive on every production. -/
theorem agreementResidual_eq_zero_iff {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {B : G.ProdFun} (hB : G.IsPositiveCharge B) (R : V) :
    G.agreementResidual B Q R = 0 ↔
      ∀ p q : G.Production R, G.chartInv B Q R p = G.chartInv B Q R q := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hm := ChargedChartBijection.isShareVector_chartInv hB hQp hpos hsub
  exact (agreementResidual_eq_zero_iff_chartInv_eq_one hQ hB R).trans
    ⟨fun h p q => (h p).trans (h q).symm, eq_one_of_forall_eq hm⟩

/-- **The residual from a start vanishes exactly at unit read shares on its reach.** At priced rows
and a charge positive on every production, the residual from `s` (the visit-weighted sum of the rule
residuals, `agreementResidualFrom_eq`) is zero exactly when the read shares are `1` at every rule
reachable from `s`. -/
theorem agreementResidualFrom_eq_zero_iff {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {B : G.ProdFun} (hB : G.IsPositiveCharge B) (s : V) :
    G.agreementResidualFrom B Q s = 0 ↔
      ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R, G.chartInv B Q R p = 1 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hres0 := agreementResidual_nonneg hQ hB
  have hunit := agreementResidual_eq_zero_iff_chartInv_eq_one hQ hB
  rw [agreementResidualFrom_eq]
  have hterm : ∀ R ∈ Finset.univ, 0 ≤ G.treeLawVisitation Q s R * G.agreementResidual B Q R :=
    fun R _ => mul_nonneg (treeLawVisitation_nonneg hQp.1 s R) (hres0 R)
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro h R hR
    have hv := (treeLawVisitation_pos_iff_mem_downClosure hQp hpos hsub s R).2 hR
    exact (hunit R).1 ((mul_eq_zero.1 (h R (Finset.mem_univ R))).resolve_left hv.ne')
  · intro h R _
    by_cases hR : R ∈ Condensation.downClosure G s
    · rw [(hunit R).2 (h R hR), mul_zero]
    · rw [treeLawVisitation_eq_zero_of_not_mem_downClosure hQp.1 hR, zero_mul]

/-! ### Reading at a changed charge -/

/-- **Reading at a changed charge.** On a productive skeleton, let `P` be a priced grammar at equal
shares (its charge arbitrary, in use `γ·e^h`), `γ` a charge positive on every production and `s` a
start. Read at `γ`: the mean accumulated `γ`-charge under the output `Q` of `P` is `Γ̄^γ_Q`; the
read shares are the change of chart `Γ̄^γ_Q(p)·Γ̄(R)/(Γ̄^γ_Q(R)·Γ̄(p))`, `Γ̄` the expected charges
of `P`; the residual from `s` vanishes exactly when `Q` is the equal-share pricing at `γ` on the
rules reachable from `s`; and some nonzero exponent leaves the equal-share pricing at `γ` in place.
-/
theorem cross_changed_charge_reading (hprod : G.Productive) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (P : G.PricedGrammar) (hPm : P.shares = G.equalShares)
    (s : V) :
    (∀ R : V, Integrable (fun τ : G.Derivation R => τ.pathStat γ) (P.derivationMeasure R) ∧
      P.statMean γ R = G.expectedCharge γ P.output R) ∧
    (∀ (R : V) (p : G.Production R), G.chartInv γ P.output R p =
      G.prodChargeAtExpected γ P.output R p * P.solvedCharge R /
        (G.expectedCharge γ P.output R * P.prodSolvedCharge R p)) ∧
    (G.agreementResidualFrom γ P.output s = 0 ↔
      ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R,
        P.output R p = G.chart γ G.equalShares R p) ∧
    ∃ h' : G.ProdFun, h' ≠ 0 ∧
      G.chart (fun R p => γ R p * Real.exp (h' R p)) G.equalShares = G.chart γ G.equalShares := by
  have hsub := P.isSubcriticalLaw_output
  have hdrawn : Skeleton.IsDrawnRows G P.output := Or.inl ⟨P, rfl⟩
  have hQ := Skeleton.isProperLaw_of_isDrawnRows hdrawn
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hdrawn
  -- the shares of `P` read back at its own charge
  have hown : G.chartInv P.charge P.output = P.shares := by
    have hc : G.chart P.charge P.shares = P.output := by
      rw [chart_eq, ChargedLfp.chargedLfp_eq_solvedCharge]
      rfl
    rw [← hc]
    exact ChargedChartBijection.chartInv_chart hprod P.charge_pos P.isShareVector
  refine ⟨fun R => ⟨P.integrable_pathStat γ R,
      statMean_eq_expectedCharge P γ R⟩,
    fun R p => ?_, ?_, ?_⟩
  · rw [ImportedLaw.chartInv_eq_chartInv_mul (γ' := γ) P.charge_pos hQ hsub R p, hown, hPm,
      PricedOutputCharacterization.prodChargeAtExpected_output,
      PricedOutputCharacterization.expectedCharge_output]
    have h1 : G.equalShares R p = 1 := rfl
    rw [h1]
    ring
  · have hm := ChargedChartBijection.isShareVector_chartInv hγ hQ hpos hsub
    have hchart := ChargedChartBijection.chart_chartInv hγ hQ hpos hsub
    have hclosed : ∀ (m : G.ProdFun) (T : V), T ∈ Condensation.downClosure G s →
        ∀ (q : G.Production T), m T q ≠ 0 → ∀ S, G.mult T q S ≠ 0 →
          S ∈ Condensation.downClosure G s :=
      fun _ _ hT _ _ _ hS => PoweredDivergence.mem_downClosure_of_mult hT hS
    rw [agreementResidualFrom_eq_zero_iff hdrawn hγ s]
    constructor
    · intro h1 R hR p
      have h2 := chart_congr_on (γ := γ) (m' := G.equalShares) (hclosed _) h1 R hR p
      rwa [hchart] at h2
    · intro h1 R hR p
      exact shares_eq_of_chart_eq_on hγ (IsShareVector.isClosedShare G hm)
        (IsShareVector.isClosedShare G isShareVector_equalShares)
        (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hprod)
        (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          isShareVector_equalShares.1 hprod)
        (by rw [hchart]; exact hsub)
        (fun _ hT _ _ _ hS => PoweredDivergence.mem_downClosure_of_mult hT hS)
        (fun T hT q => by rw [hchart]; exact h1 T hT q) R hR p
  · obtain ⟨p⟩ := Fintype.card_pos_iff.1 (G.n_pos s)
    refine ⟨fun _ _ => 1, fun h0 => ?_, ?_⟩
    · have := congrFun (congrFun h0 s) p
      exact one_ne_zero this
    · have hfun : (fun R (p : G.Production R) => γ R p * Real.exp 1) = Real.exp 1 • γ := by
        funext R p
        exact mul_comm _ _
      rw [hfun]
      exact ChargeRescale.chart_smul G γ _ (Real.exp_pos 1)

end CrossAgreement

end PricedGrammars
