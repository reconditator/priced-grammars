/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The census graded by a charge, the entropy rate per unit charge and its readings as ratios of
  means, and the exchange rate

Rows `Q(p|R)` give each complete derivation `τ` the probability `P(τ) = Π_{u ∈ τ} Q(p_u|R_u)`, and a
charge `B` on the skeleton gives it the accumulated charge `Γ_B(τ) = Σ_{u ∈ τ} B(p_u)` (the path
total `Derivation.pathStat B`). This module names the objects that read the law in the accounting of
`B`: the charged powered sums `Z^B_{β,z}(s) = Σ_τ P(τ)^β·e^{−z·Γ_B(τ)}` with their production-level
operator and its iteration from zero, the charge-graded pressure (the infimum of the rates `z` at
which the charged powered sum is finite), the entropy rate per unit of `B`-charge
`h_B = H(s)/E_Q[Γ_B]`, the exchange rate between two charges, and the code-length charge of a
strictly positive law. At proper rows with a subcritical mean matrix, on a skeleton, and at a
positive charge `B`, it then reads both numbers of `h_B` as expectations under the derivation law
and shows the ratio is not a junk value:

* the entropy is the mean code length `E[−ln P(τ)]`, the cross expected charge is the mean
  accumulated charge `E[Γ_B(τ)]`, and the latter is strictly positive;
* at the unit charge the cross expected charge is the expected size `E|τ|`, so `h_{γ_u}` is the
  entropy per node;
* `h_B = h_{γ_u}·E|τ|/E[Γ_B]`: the rate per unit of `B`-charge is the rate per node rescaled by the
  number of nodes per unit of charge.

## Main definitions

* `Skeleton.chargedPoweredSum` — `Z^B_{β,z}(s) = Σ_τ P(τ)^β·e^{−z·Γ_B(τ)} ∈ [0, ∞]`.
* `Skeleton.chargedPoweredStep`, `Skeleton.chargedPoweredIter` — the operator
  `Y ↦ (R ↦ Σ_p Q(p|R)^β·e^{−z·B(p)}·Π_S Y(S)^{c_p(S)})` on `V → [0, ∞]` and its iterates from
  zero.
* `Skeleton.chargeGradedPressure` — `𝒫_B(β) = inf {z ∈ ℝ : Z^B_{β,z}(s) < ∞}` in `EReal`.
* `Skeleton.entropyRatePerCharge` — `h_B = H(s)/𝔼_Q[Γ_B]`, with `𝔼_Q[Γ_B]` the cross expected
  charge `expectedCharge B Q s`.
* `Skeleton.exchangeRate` — `xr_{A→B} = 𝔼_Q[Γ_B]/𝔼_Q[Γ_A]`.
* `Skeleton.codeLengthCharge` — the charge `1 + γ^code_{Q′}` with
  `γ^code_{Q′}(p) = −ln Q′(p|R)`, the code-length statistic `codeStat Q′`.

## Main results

The charged census (no hypothesis beyond those named):

* `Skeleton.chargedPoweredSum_zero` — at rate `z = 0` the charged powered sum is the
  powered sum `Skeleton.poweredSum` of `PoweredSums`, whatever the charge.
* `Skeleton.codeLengthCharge_apply`, `Skeleton.isPositiveCharge_codeLengthCharge` —
  the code-length charge is `1 − ln Q′(p|R)`, a positive charge at rows in `[0, 1]`.
* `Skeleton.chargedPoweredStep_mono` — the charged powered operator is monotone;
  `Skeleton.antitone_chargedPoweredSum` — at a nonnegative function `B` in place of the charge the
  charged powered sum is nonincreasing in the rate.

The entropy rate per unit charge, read as means (proper rows with a subcritical mean matrix):

* `Skeleton.entropyRatePerCharge_eq_integral_div_integral` — `h_B` is the ratio of the mean
  code length to the mean accumulated `B`-charge, for every charge `B`.
* `Skeleton.entropyRatePerCharge_eq_mul_div` — `h_B = h_{γ_u}·E|τ|/E[Γ_B]`.
* `Skeleton.entropyRatePerCharge_readings` — the readings together, at a positive charge
  `B`: integrability of the code length, the
  accumulated charge and the size; the entropy, the cross expected charge and the expected size
  as their means; strict positivity of the cross expected charge; `h_{γ_u}` as entropy per node; and
  the rescaling identity.
* `Skeleton.antitone_chargedPoweredSum_of_isPositiveCharge` — at a positive charge the charged
  powered sum is nonincreasing in the rate.

## Modeling decisions

* **The law is read, not changed.** Every object and statement takes the rows `Q` (a priced
  grammar's output, the drawn rows of a cut pricing, an external law) and one or two charges, and
  returns numbers. The factor `P(τ)^β·e^{−z·Γ_B(τ)}` is summed as a number; it is never normalised
  into a law and no row is reweighted.
* **The charged powered sum is the sum over derivations.** As for `Skeleton.poweredSum` and
  `twoLawPoweredSum`, `chargedPoweredSum` is the `ℝ≥0∞`-valued `tsum` over the derivations from
  `s`; that it is the least solution of the production-level system and the supremum of the
  iterates from zero is a theorem, not the definition. Conventions of `ENNReal.rpow` for
  `P(τ)^β`: `0^0 = 1`, `0^β = 0` for `β > 0`, `0^β = ∞` for `β < 0`; a negative `P(τ)` counts as
  `0`. The factor `e^{−z·Γ_B(τ)}` is `ENNReal.ofReal` of a positive real, finite and positive at
  every `z`.
* **The charge-graded pressure is `EReal`-valued**: the infimum of the real rates `z` with a finite
  charged powered sum from `s`. VALUE `⊥` when every real rate gives a finite sum, `⊤` when none
  does.
* **Expected charges are the cross expected charges.** `𝔼_Q[Γ_B]` is the
  `expectedCharge B Q s` (the Neumann solve `Σ_k M_Q^k·d^B_Q` at the rows `Q`; JUNK VALUE `0`
  off summability). At a priced grammar with its own charge it is the solved charge `Γ̄(s)` (a
  theorem); at the drawn rows of a cut pricing, read on the full skeleton, it is the re-chart's
  solved charge `Γ̄′(s)` at a positive charge `B`.
* **Division convention.** `entropyRatePerCharge` and `exchangeRate` divide by an expected charge;
  VALUE `0` where it vanishes (Lean's `a / 0 = 0`). The entropy is the `derivationEntropy` (JUNK
  VALUE `0` off summability). Positivity of the charge is what keeps the denominator of the readings
  away from that convention: at proper subcritical rows the cross expected charge of a positive
  charge is strictly positive.
* **The code-length charge** uses `Real.log` (`ln 0 = 0`), so a production of zero row carries
  charge `1`; at rows in `(0, 1]` it is the step charge `1 + cost` whose cost is the code length.

## Scope

* Nothing here proves that the charged powered sum is the least solution of its system or the
  supremum of the iterates, or any comparison of the charge-graded pressure with the node-graded
  pressure, or that the discovery exponent is read off the charge-graded pressure.
* For the entropy rate and the exchange rate, the only identities proved are the readings as
  ratios of means and the rescaling `h_B = h_{γ_u}·E|τ|/E[Γ_B]`; no reciprocity or chaining of
  exchange rates, no bound on `h_B`, and no comparison of `h_B` across charges beyond the
  rescaling is proved. The readings need proper rows with a subcritical mean matrix; nothing is
  stated at rows that are not subcritical.
* Nothing here proves that the cross expected charge at the code-length charge is the expected
  size plus the entropy plus the divergence.

## Tags

charged powered sum, graded pressure, entropy rate, exchange rate, code length, cross entropy,
accumulated charge, expected size, derivation law
-/

@[expose] public section
section ChargedPoweredSums

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The charged powered system -/

/-- **The charged powered sum** of rows `Q` at a charge `B`, an order `β` and a rate `z`:
`Z^B_{β,z}(s) = Σ_τ P(τ)^β·e^{−z·Γ_B(τ)}` over all derivations from `s`, in `[0, ∞]`, with
`Γ_B(τ) = τ.pathStat B` the accumulated charge. `ENNReal.rpow` conventions for `P(τ)^β`
(`0^0 = 1`, `0^β = ∞` for `β < 0`; a negative `P(τ)` counts as `0`). -/
noncomputable def chargedPoweredSum (Q B : G.ProdFun) (β z : ℝ) (s : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s,
    ENNReal.ofReal (τ.prob Q) ^ β * ENNReal.ofReal (Real.exp (-(z * τ.pathStat B)))

/-- Unfolding the charged powered sum. -/
lemma chargedPoweredSum_eq (Q B : G.ProdFun) (β z : ℝ) (s : V) :
    G.chargedPoweredSum Q B β z s
      = ∑' τ : G.Derivation s,
          ENNReal.ofReal (τ.prob Q) ^ β * ENNReal.ofReal (Real.exp (-(z * τ.pathStat B))) :=
  rfl

/-- **At rate zero the charged powered sum is the powered sum**, whatever the charge. -/
lemma chargedPoweredSum_zero (Q B : G.ProdFun) (β : ℝ) (s : V) :
    G.chargedPoweredSum Q B β 0 s = G.poweredSum Q β s := by
  simp [chargedPoweredSum_eq, poweredSum_eq]

open scoped Classical in
/-- **The charged powered operator** of rows `Q` at a charge `B`, an order `β` and a rate `z`:
`Y ↦ (R ↦ Σ_p Q(p|R)^β·e^{−z·B(p)}·Π_S Y(S)^{c_p(S)})` on `V → [0, ∞]` (`ENNReal.rpow` for the row
power, natural powers for the multiplicities). -/
noncomputable def chargedPoweredStep (Q B : G.ProdFun) (β z : ℝ) (Y : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  fun R =>
    ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β * ENNReal.ofReal (Real.exp (-(z * B R p))) *
      ∏ S, Y S ^ G.mult R p S

/-- The charged powered operator at a rule. -/
lemma chargedPoweredStep_apply (Q B : G.ProdFun) (β z : ℝ) (Y : V → ℝ≥0∞) {R : V}
    :
    G.chargedPoweredStep Q B β z Y R
      = ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β * ENNReal.ofReal (Real.exp (-(z * B R p)))
          *
          ∏ S, Y S ^ G.mult R p S := by
  classical
  simp [chargedPoweredStep]

/-- **The iteration of the charged powered operator from zero**: its `t`-th iterate at the zero
vector. -/
noncomputable def chargedPoweredIter (Q B : G.ProdFun) (β z : ℝ) (t : ℕ) : V → ℝ≥0∞ :=
  (G.chargedPoweredStep Q B β z)^[t] 0

/-- The iteration starts at zero. -/
@[simp]
lemma chargedPoweredIter_zero (Q B : G.ProdFun) (β z : ℝ) :
    G.chargedPoweredIter Q B β z 0 = 0 := rfl

/-- One more step of the iteration applies the charged powered operator. -/
lemma chargedPoweredIter_succ (Q B : G.ProdFun) (β z : ℝ) (t : ℕ) :
    G.chargedPoweredIter Q B β z (t + 1)
      = G.chargedPoweredStep Q B β z (G.chargedPoweredIter Q B β z t) :=
  Function.iterate_succ_apply' _ _ _

/-! ### The charge-graded pressure -/

/-- **The charge-graded pressure** of rows `Q` at a charge `B`, from `s`, at an order `β`:
`𝒫_B(β) = inf {z ∈ ℝ : Z^B_{β,z}(s) < ∞}` in `EReal`. VALUE `⊥` when every real rate gives a
finite charged powered sum, `⊤` when none does. -/
noncomputable def chargeGradedPressure (Q B : G.ProdFun) (s : V) (β : ℝ) : EReal :=
  sInf ((fun z : ℝ => (z : EReal)) '' {z : ℝ | G.chargedPoweredSum Q B β z s ≠ ⊤})

/-- Unfolding the charge-graded pressure. -/
lemma chargeGradedPressure_eq (Q B : G.ProdFun) (s : V) (β : ℝ) :
    G.chargeGradedPressure Q B s β
      = sInf ((fun z : ℝ => (z : EReal)) '' {z : ℝ | G.chargedPoweredSum Q B β z s ≠ ⊤}) :=
  rfl

/-! ### The entropy rate per unit charge and the exchange rate -/

section Rates

variable [DecidableEq V]

/-- **The entropy rate per unit charge** of rows `Q` at a charge `B`, from `s`:
`h_B = H(s)/𝔼_Q[Γ_B]`, with `H(s)` the `derivationEntropy` and `𝔼_Q[Γ_B]` the cross
expected charge `expectedCharge B Q s`. VALUE `0` where the expected charge
vanishes; it
inherits the junk values of both. -/
noncomputable def entropyRatePerCharge (Q B : G.ProdFun) (s : V) : ℝ :=
  G.derivationEntropy Q s / G.expectedCharge B Q s

/-- Unfolding the entropy rate per unit charge. -/
lemma entropyRatePerCharge_eq (Q B : G.ProdFun) (s : V) :
    G.entropyRatePerCharge Q B s = G.derivationEntropy Q s / G.expectedCharge B Q s := rfl

/-- **The exchange rate** from a charge `A` to a charge `B` of rows `Q`, from `s`:
`xr_{A→B} = 𝔼_Q[Γ_B]/𝔼_Q[Γ_A]`, a ratio of cross expected charges. VALUE `0` where
`𝔼_Q[Γ_A]` vanishes. -/
noncomputable def exchangeRate (Q A B : G.ProdFun) (s : V) : ℝ :=
  G.expectedCharge B Q s / G.expectedCharge A Q s

/-- Unfolding the exchange rate. -/
lemma exchangeRate_eq (Q A B : G.ProdFun) (s : V) :
    G.exchangeRate Q A B s = G.expectedCharge B Q s / G.expectedCharge A Q s := rfl

end Rates

/-! ### The code-length charge -/

/-- **The code-length charge** of rows `Q′`: `1 + γ^code_{Q′}` with `γ^code_{Q′}(p) = −ln Q′(p|R)`
the code-length statistic `codeStat Q′` — the step charge whose cost is the code length in
the code of `Q′`. VALUE `1` at a production of zero row (`ln 0 = 0`). -/
noncomputable def codeLengthCharge (Q' : G.ProdFun) : G.ProdFun :=
  fun R p => 1 + G.codeStat Q' R p

/-- The code-length charge is `1 − ln Q′(p|R)`. -/
@[simp]
lemma codeLengthCharge_apply (Q' : G.ProdFun) (R : V) (p : G.Production R) :
    G.codeLengthCharge Q' R p = 1 - Real.log (Q' R p) := by
  simp [codeLengthCharge, sub_eq_add_neg]

/-- At rows in `[0, 1]` the code-length charge is a positive charge (at least one). -/
lemma isPositiveCharge_codeLengthCharge {Q' : G.ProdFun}
    (h : ∀ R (p : G.Production R), 0 ≤ Q' R p ∧ Q' R p ≤ 1) :
    G.IsPositiveCharge (G.codeLengthCharge Q') :=
  fun R p => by
    rw [codeLengthCharge_apply]
    have := Real.log_nonpos (h R p).1 (h R p).2
    linarith

/-- **The charged powered operator is monotone.** -/
theorem chargedPoweredStep_mono {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q B : G.ProdFun) (β z : ℝ) : Monotone
    (G.chargedPoweredStep Q B β z) := by
  intro Y Y' hY R
  rw [G.chargedPoweredStep_apply Q B β z Y,
    G.chargedPoweredStep_apply Q B β z Y']
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_right (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hY S) _) _

/-- **The charged powered sum is nonincreasing in the rate**, at a nonnegative function in place
of the charge: a larger rate discounts every derivation more. -/
theorem antitone_chargedPoweredSum {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {B : G.ProdFun}
    (hB : ∀ (T : V) (q : G.Production T), (0 : ℝ) ≤ B T q) (Q : G.ProdFun) (β : ℝ) (R : V) :
        Antitone
    fun z
    ↦ G.chargedPoweredSum Q B β z R := by
  intro z z' hzz'
  simp only [chargedPoweredSum_eq]
  refine ENNReal.tsum_le_tsum fun τ => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  exact Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right hzz' (ChargeStatistic.pathStat_nonneg hB τ)))

end Skeleton

end PricedGrammars

end ChargedPoweredSums

section EntropyRateReadings

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The entropy rate per unit charge is a ratio of means**: `h_B = E[−ln P(τ)]/E[Γ_B(τ)]` under
the derivation law of proper subcritical rows. -/
theorem entropyRatePerCharge_eq_integral_div_integral {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (B : G.ProdFun) (s : V) :
    G.entropyRatePerCharge Q B s =
      (∫ τ, τ.codeLength Q ∂G.derivationMeasure Q hQp s) /
        ∫ τ, τ.pathStat B ∂G.derivationMeasure Q hQp s := by
  rw [entropyRatePerCharge_eq, derivationEntropy_eq_integral_codeLength hQp hsub,
    expectedCharge_eq_integral_pathStat hQp hsub]

/-- **The rate per unit charge is the rate per node rescaled**: `h_B = h_{γ_u}·E|τ|/E[Γ_B]`, at
proper subcritical rows, with `γ_u` the unit charge. -/
theorem entropyRatePerCharge_eq_mul_div {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (B : G.ProdFun) (s : V) :
    G.entropyRatePerCharge Q B s =
      G.entropyRatePerCharge Q G.unitCharge s *
        (∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s) /
          G.expectedCharge B Q s := by
  have hN : 0 < G.expectedCharge G.unitCharge Q s :=
    ChargedChartBijection.expectedCharge_pos (fun _ _ => zero_lt_one) hQp hsub s
  rw [← (derivation_mean_readings hQp hsub s).2.2.2, entropyRatePerCharge_eq,
    entropyRatePerCharge_eq, div_mul_cancel₀ _ hN.ne']

/-- **The entropy rate per unit charge, read as means.** On a skeleton, at proper rows with a
subcritical mean matrix, from a start `s`, at a positive charge `B`: the code length is integrable
and its mean is the entropy; the accumulated `B`-charge is integrable, its mean is the cross
expected charge and is positive; `h_B` is the ratio of the two means; the size is integrable and its
mean is the cross expected charge at the unit charge; at `γ_u`, the unit charge, `h_{γ_u}` is the
entropy per node; and `h_B = h_{γ_u}·E|τ|/E[Γ_B]`. -/
theorem entropyRatePerCharge_readings {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) {B : G.ProdFun}
    (hB : G.IsPositiveCharge B) :
    Integrable (fun τ : G.Derivation s => τ.codeLength Q) (G.derivationMeasure Q hQp s) ∧
    G.derivationEntropy Q s = ∫ τ, τ.codeLength Q ∂G.derivationMeasure Q hQp s ∧
    Integrable (fun τ : G.Derivation s => τ.pathStat B) (G.derivationMeasure Q hQp s) ∧
    G.expectedCharge B Q s = ∫ τ, τ.pathStat B ∂G.derivationMeasure Q hQp s ∧
    0 < G.expectedCharge B Q s ∧
    G.entropyRatePerCharge Q B s =
      (∫ τ, τ.codeLength Q ∂G.derivationMeasure Q hQp s) /
        ∫ τ, τ.pathStat B ∂G.derivationMeasure Q hQp s ∧
    Integrable (fun τ : G.Derivation s => (DerivationLaw.nodeCount τ : ℝ))
      (G.derivationMeasure Q hQp s) ∧
    G.expectedCharge G.unitCharge Q s =
      ∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s ∧
    G.entropyRatePerCharge Q G.unitCharge s =
      G.derivationEntropy Q s /
        ∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s ∧
    G.entropyRatePerCharge Q B s =
      G.entropyRatePerCharge Q G.unitCharge s *
        (∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s) /
          G.expectedCharge B Q s :=
  ⟨integrable_codeLength_of_isSubcriticalLaw hQp hsub s,
    derivationEntropy_eq_integral_codeLength hQp hsub s,
    integrable_pathStat_of_isSubcriticalLaw hQp hsub B s,
    expectedCharge_eq_integral_pathStat hQp hsub B s,
    ChargedChartBijection.expectedCharge_pos hB hQp hsub s,
    entropyRatePerCharge_eq_integral_div_integral hQp hsub B s,
    (derivation_mean_readings hQp hsub s).2.2.1,
    (derivation_mean_readings hQp hsub s).2.2.2,
    by rw [entropyRatePerCharge_eq, (derivation_mean_readings hQp hsub s).2.2.2],
    entropyRatePerCharge_eq_mul_div hQp hsub B s⟩

open Filter Topology PricedGrammars.BatchCollision in
/-- At a positive charge the charged powered sum is nonincreasing in the rate `z`. -/
theorem antitone_chargedPoweredSum_of_isPositiveCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {B : G.ProdFun} (hB : G.IsPositiveCharge B)
    (Q : G.ProdFun) (β : ℝ) (R : V) : Antitone fun z ↦ G.chargedPoweredSum Q B β z R :=
  antitone_chargedPoweredSum (fun T q => (hB T q).le) Q β R

end Skeleton

end PricedGrammars

end EntropyRateReadings
